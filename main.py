import asyncio
import base64
import io
import json
import math
import os
import random
import sys
import zlib
from functools import lru_cache

import pygame

TILE = 64
H = TILE // 2
Q = TILE // 4
CHUNK = 12          # mỗi chunk gồm 12x12 ô
SEED = 1337
PLAYER_SCALE = 2    # phóng to sprite nhân vật (nearest, giữ pixel sắc nét)
PLAYER_SPEED = 230  # pixel / giây
HALF_W = 12         # nửa bề rộng hộp va chạm ở chân
BOX_H = 16          # chiều cao hộp va chạm

GRASS, SAND, WATER = 0, 1, 2

# Hotbar: kích thước ảnh gốc 256x53, 8 ô
HOTBAR_N = 8
BAR_W, BAR_H = 256, 53
SLOT_X0, SLOT_Y0 = 12.0, 14.0    # ô đầu tiên (pixel ảnh gốc)
SLOT_PITCH = 29.21
SLOT_W, SLOT_H = 27.0, 26.0

# Lề an toàn: trên điện thoại, cửa sổ pygame có thể lớn hơn vùng nhìn thấy
# nên joystick/hotbar bị cắt. Tăng số này nếu vẫn bị cắt, giảm nếu thừa chỗ trống.
ON_ANDROID = "ANDROID_ROOT" in os.environ or "ANDROID_DATA" in os.environ
SAFE_X = 0.055 if ON_ANDROID else 0.0   # tỉ lệ theo bề rộng cửa sổ (mỗi bên)
SAFE_Y = 0.11 if ON_ANDROID else 0.0    # tỉ lệ theo chiều cao cửa sổ (trên và dưới)
GRASS_COLOR = (112, 189, 35)

SPR = {}            # sprite đã nạp (điền trong load_sprites)
ANIM = {}           # (hành động, hướng, lật?) -> danh sách frame

FLOWERS = [f"flower_y{i}" for i in range(6)] + [f"flower_b{i}" for i in range(6)]
PEBBLES = [f"s_pebble{i}" for i in range(5)]

SAVE_NAME = "world_save.json"

# ---------- Máu, quái, hồi sinh ----------
HP_MAX = 10
HIT_COOLDOWN = 1.0       # giây bất tử sau khi bị đánh
REGEN_DELAY = 6.0        # giây không bị đánh thì bắt đầu hồi máu
REGEN_RATE = 0.2         # máu hồi mỗi giây
DEATH_COST = 2           # chết: phải chọn mất bấy nhiêu thứ (cả chồng) để hồi sinh
HP_FILL_X0, HP_FILL_X1 = 50, 147    # vùng thanh đỏ trong ảnh thanh máu
ATTACK_DMG = 1           # sát thương mỗi lần chạm vào quái (có rìu/cúp thì +1)
SLIME_HP = 3
SLIME_DMG = 2            # máu người chơi mất mỗi lần bị chạm
SLIME_SPEED = 70
SLIME_WANDER = 25
SLIME_SIGHT = 320
SLIME_MAX = 8            # tối đa quái cùng lúc (cả thế giới)
ZONE_SLIME_MAX = 3       # tối đa quái trong mỗi vùng hắc ám
SLIME_SPAWN_EVERY = (5.0, 10.0)
SLIME_SPAWN_DIST = (380, 560)
SLIME_DESPAWN = 1500
SLIME_HIT_DIST = 30
SLIME_RECOIL = 260
SLIME_KNOCK = 300
SLIME_TAP_R = 46         # chạm cách quái bao xa (pixel) vẫn tính là trúng
HP_CACHE = {}
# ---------- Đói + ăn ----------
HUNGER_MAX = 10
HUNGER_DRAIN = 0.04      # đói mất mỗi giây (hết từ đầy sau ~4 phút)
STARVE_EVERY = 4.0       # hết đói: cứ mỗi bấy nhiêu giây mất 1 máu (không chết vì đói, dừng ở 1 máu)
# nông sản ăn được: vật -> (đói hồi, máu hồi)
FOOD = {"carrot": (2, 1), "corn": (3, 1), "wheat": (1, 0.5), "radish": (2, 1), "tomato": (2, 1.5)}
HUNGER_NOW = [float(HUNGER_MAX)]   # bản sao để save_game lưu
_SLIME_SHADOW = []
_DEATH_FONT = []

# ---------- Đào / đặt / chế tạo ----------
REACH = 170          # tầm với (pixel): phải đứng gần mới đặt/đào được
HOLD_TAP = 0.25      # giữ lâu hơn số giây này = đào, nhả sớm hơn = chạm (đặt)
# vật đào được trong thế giới: tên sprite -> (vật nhận được, số giây đào)
MINEABLE = {"g_stump": ("stump", 3.0), "g_stones": ("stone", 5.0), "s_stones": ("stone", 5.0)}
BLOCK_DIG = {"wood": ("wood", 3.0)}          # khối đã đặt -> (vật nhận lại, số giây đào)
ITEM_ICON = {"stump": "g_stump", "stone": "g_stones", "wood": "b_wood"}
ITEM_NAME = {"stump": "Stump", "stone": "Stone", "wood": "Wood"}
BLOCK_SPR = {"wood": "b_wood"}                 # khối -> tên sprite
BLOCK_TOOL = {}                                # khối -> loại dụng cụ đào nhanh (axe / pickaxe)
TOOL_DEF = {}                                  # tên dụng cụ -> {"type", "speed"}
DROP_TOOL = {"stump": "axe", "stone": "pickaxe"}   # vật tự nhiên -> dụng cụ hợp
RECIPES = []                                   # [{"inputs": [(vật, số)], "output": vật, "count": n}]
CRAFT_FILE = "craft.json"
REMOVED = set()      # ô có vật tự nhiên đã bị đào mất
BLOCKS = {}          # (gx, gy) -> tên khối do người chơi đặt (wood, cobblestone, ...)
ICON_CACHE = {}

# ---------- Vùng hắc ám + trụ hắc ----------
ZONE_CELL = 26           # thế giới chia ô 26x26; mỗi ô có thể có 1 vùng hắc ám
ZONE_CHANCE = 0.62       # xác suất mỗi ô có vùng hắc ám (rải rác khắp nơi)
ZONE_NEAR_ORIGIN = 16    # không đặt vùng hắc ám sát chỗ bắt đầu
SPAWN_RANGE = 900        # chỉ sinh quái ở vùng hắc ám cách người chơi gần hơn số này (pixel)
PILLAR_HP = 8            # máu của trụ hắc
DEAD_PILLARS = set()     # trụ hắc đã bị phá -> vùng đó hết sinh quái (được lưu trong save)
PILLAR_HURT = {}         # trụ đang bị đánh dở: (gx, gy) -> máu còn lại
PILLAR_FLASH = {}        # hiệu ứng nháy khi trụ bị đánh
ATTACK_BONUS = {"sword": 2, "axe": 1, "pickaxe": 1, "hoe": 1}   # cộng thêm sát thương lên quái (mặc định theo loại)
PILLAR_DMG = {"pickaxe": 3, "sword": 2, "axe": 2, "hoe": 2}      # sát thương lên trụ hắc (tay không = 1)

# ---------- Cày đất + trồng cây ----------
FARM_CELL = 44           # mỗi ô trong ảnh farm_cells là 44x44
FARM_ORDER = ["soil0", "soil1", "soil2", "sprout", "wheat_mid", "carrot_1", "carrot_2", "corn_1", "corn_2",
              "wheat_2", "radish_0", "radish_1", "radish_2", "tomato_1", "tomato_2", "tomato_3"]
SEED_CHANCE = 0.3        # cày 1 ô cỏ: xác suất nhặt được hạt giống ngẫu nhiên
# name = tên hiển thị, time = số giây mỗi giai đoạn lớn, stages = ảnh từng giai đoạn (cuối = chín)
CROP_DEF = {
    "carrot": {"name": "Carrot", "seed": "carrot_seed", "item": "carrot", "time": 20.0,
               "stages": ["sprout", "carrot_1", "carrot_2"]},
    "corn":   {"name": "Corn",   "seed": "corn_seed",   "item": "corn",   "time": 28.0,
               "stages": ["sprout", "corn_1", "corn_2"]},
    "wheat":  {"name": "Wheat",  "seed": "wheat_seed",  "item": "wheat",  "time": 24.0,
               "stages": ["sprout", "wheat_mid", "wheat_2"]},
    "radish": {"name": "Radish", "seed": "radish_seed", "item": "radish", "time": 16.0,
               "stages": ["radish_0", "radish_1", "radish_2"]},
    "tomato": {"name": "Tomato", "seed": "tomato_seed", "item": "tomato", "time": 20.0,
               "stages": ["sprout", "tomato_1", "tomato_2", "tomato_3"]},
}
SEED_OF = {}             # hạt giống -> loại cây (điền trong register_farm)
TILLED = set()           # ô đất đã cày (được lưu trong save)
CROPS = {}               # (gx, gy) -> {"type": loại cây, "age": số giây đã lớn} (được lưu trong save)


# ---------- Noise ----------
def hash2(x, y, seed):
    n = (x * 374761393 + y * 668265263 + seed * 1442695041) & 0xFFFFFFFF
    n = ((n ^ (n >> 13)) * 1274126177) & 0xFFFFFFFF
    n ^= n >> 16
    return n / 0xFFFFFFFF


def smooth(t):
    return t * t * (3 - 2 * t)


def value_noise(x, y, seed):
    x0, y0 = math.floor(x), math.floor(y)
    fx, fy = smooth(x - x0), smooth(y - y0)
    a = hash2(x0, y0, seed)
    b = hash2(x0 + 1, y0, seed)
    c = hash2(x0, y0 + 1, seed)
    d = hash2(x0 + 1, y0 + 1, seed)
    top = a + (b - a) * fx
    bottom = c + (d - c) * fx
    return top + (bottom - top) * fy


def fbm(x, y):
    total, amp, freq, norm = 0.0, 1.0, 1.0, 0.0
    for i in range(4):
        total += value_noise(x * freq, y * freq, SEED + i * 101) * amp
        norm += amp
        amp *= 0.5
        freq *= 2.0
    return total / norm


@lru_cache(maxsize=200000)
def terrain(tx, ty):
    h = fbm(tx * 0.07, ty * 0.07)
    if h < 0.42:
        return WATER
    if h < 0.48:
        return SAND
    return GRASS


# ---------- Sprite ----------
def load_sprites():
    for name, data in SPRITES.items():
        raw = base64.b64decode("".join(data))
        img = pygame.image.load(io.BytesIO(raw), name + ".png").convert_alpha()
        if name.startswith("p_"):
            w, h = img.get_size()
            img = pygame.transform.scale(img, (w * PLAYER_SCALE, h * PLAYER_SCALE))
        SPR[name] = img
    bars = SPR["hp_bars"]
    bw, bh = bars.get_width(), bars.get_height() // 2
    SPR["hp_full"] = bars.subsurface((0, 0, bw, bh)).copy()
    SPR["hp_empty"] = bars.subsurface((0, bh, bw, bh)).copy()
    for action, n in (("idle", 3), ("run", 4)):
        for d in ("down", "side", "up"):
            frames = [SPR[f"p_{action}_{d}_{i}"] for i in range(n)]
            ANIM[(action, d, False)] = frames
            if d == "side":   # sprite gốc quay sang phải, lật để quay sang trái
                ANIM[(action, d, True)] = [pygame.transform.flip(f, True, False) for f in frames]
            else:
                ANIM[(action, d, True)] = frames
    load_craft()


DEFAULT_CRAFT_TEXT = r'''{
  "_help": [
    "blocks: khối đặt được. tile = [hàng, cột] trong bảng 5x5 ô đá có sẵn trong game (đếm từ 0, từ trên xuống, từ trái sang).",
    "Có thể dùng ảnh riêng thay cho tile:  \"image\": \"ten_anh.png\"  (đặt cạnh file game, nên là ảnh vuông).",
    "dig_time = số giây giữ để đào khối lên lại.",
    "recipes: inputs = nguyên liệu {tên: số lượng}, output = tên vật nhận được, count = số lượng.",
    "Nguyên liệu gốc có sẵn: stump (gốc cây), stone (đá thô đào từ đống đá). Khối nào cũng dùng làm nguyên liệu được.",
    "Hotbar chỉ có 8 ô nên mỗi lần mang được tối đa 8 loại vật khác nhau.",
    "tools: dụng cụ, là vật phẩm nằm trong hotbar (chiếm 1 ô), phải cầm (chọn ô đó trong hotbar) mới có tác dụng, vứt bằng nút Drop. type = sword (kiếm: đánh quái và phá trụ hắc mạnh) hoặc hoe (cuốc: đào được mọi thứ, và chạm vào ô cỏ để cày đất; cầm hạt giống chạm vào đất cày để gieo, giữ tay vào cây để thu hoạch). Tuỳ chọn: attack = sát thương cộng thêm lên quái, pillar = sát thương lên trụ hắc. icon = [hàng, cột] trong bảng 4x8 ô đồ vật có sẵn. type = axe (rìu) hoặc pickaxe (cúp). speed = đào nhanh gấp mấy lần.",
    "Mỗi khối có thể ghi tool = axe hoặc pickaxe (không ghi thì là pickaxe). Gốc cây dùng rìu, đá thô dùng cúp."
  ],

  "tools": {
    "axe":     { "name": "Axe",     "icon": [0, 5], "type": "axe",     "speed": 3.0 },
    "pickaxe": { "name": "Pickaxe", "icon": [1, 5], "type": "pickaxe", "speed": 3.0 },
    "sword":   { "name": "Sword",   "icon": [1, 3], "type": "sword",   "speed": 1.0, "attack": 2, "pillar": 2 },
    "hoe":     { "name": "Hoe",     "icon": [3, 6], "type": "hoe",     "speed": 2.0, "attack": 1, "pillar": 2 }
  },

  "blocks": {
    "wood":             { "name": "Wood",             "sprite": "b_wood", "dig_time": 3.0, "tool": "axe" },
    "cobblestone":      { "name": "Cobblestone",      "tile": [1, 0], "dig_time": 4.0 },
    "stone_brick":      { "name": "Stone Brick",      "tile": [0, 1], "dig_time": 4.0 },
    "dark_cobblestone": { "name": "Dark Cobblestone", "tile": [2, 1], "dig_time": 4.5 },
    "blue_cobblestone": { "name": "Blue Cobblestone", "tile": [0, 3], "dig_time": 4.5 },
    "sand_cobblestone": { "name": "Sand Cobblestone", "tile": [0, 2], "dig_time": 3.5 },
    "sandstone_tile":   { "name": "Sandstone Tile",   "tile": [2, 0], "dig_time": 3.5 },
    "sandstone_path":   { "name": "Sandstone Path",   "tile": [3, 1], "dig_time": 3.5 },
    "red_brick":        { "name": "Red Brick",        "tile": [0, 0], "dig_time": 4.0 },
    "clay_brick":       { "name": "Clay Brick",       "tile": [3, 3], "dig_time": 4.0 },
    "white_brick":      { "name": "White Brick",      "tile": [4, 0], "dig_time": 4.5 },
    "black_brick":      { "name": "Black Brick",      "tile": [4, 4], "dig_time": 5.0 },
    "carved_stone":     { "name": "Carved Stone",     "tile": [4, 3], "dig_time": 5.0 },
    "concrete":         { "name": "Concrete",         "tile": [4, 1], "dig_time": 5.0 }
  },

  "recipes": [
    { "inputs": { "stump": 3, "stone": 2 },             "output": "axe",              "count": 1 },
    { "inputs": { "stump": 3, "stone": 3 },             "output": "pickaxe",          "count": 1 },
    { "inputs": { "stump": 2, "stone": 4 },             "output": "sword",            "count": 1 },
    { "inputs": { "stump": 4, "stone": 2 },             "output": "hoe",              "count": 1 },
    { "inputs": { "stump": 1 },                         "output": "carrot_seed",      "count": 2 },
    { "inputs": { "stump": 4 },                         "output": "wood",             "count": 1 },
    { "inputs": { "stone": 2 },                         "output": "cobblestone",      "count": 2 },
    { "inputs": { "cobblestone": 2 },                   "output": "stone_brick",      "count": 2 },
    { "inputs": { "cobblestone": 2, "stump": 1 },       "output": "dark_cobblestone", "count": 2 },
    { "inputs": { "cobblestone": 2, "stone": 1 },       "output": "blue_cobblestone", "count": 2 },
    { "inputs": { "cobblestone": 2, "stump": 2 },       "output": "sand_cobblestone", "count": 2 },
    { "inputs": { "sand_cobblestone": 2 },              "output": "sandstone_tile",   "count": 2 },
    { "inputs": { "sand_cobblestone": 1 },              "output": "sandstone_path",   "count": 1 },
    { "inputs": { "stone_brick": 2, "stump": 1 },       "output": "red_brick",        "count": 2 },
    { "inputs": { "red_brick": 2 },                     "output": "clay_brick",       "count": 2 },
    { "inputs": { "stone_brick": 2, "stone": 2 },       "output": "white_brick",      "count": 2 },
    { "inputs": { "dark_cobblestone": 2 },              "output": "black_brick",      "count": 2 },
    { "inputs": { "stone_brick": 2 },                   "output": "carved_stone",     "count": 1 },
    { "inputs": { "stone": 3 },                         "output": "concrete",         "count": 3 }
  ]
}
'''


def load_craft():
    """Đọc craft.json (nằm cạnh file game; chưa có thì tự tạo). Lỗi thì dùng bản mặc định."""
    base = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(base, CRAFT_FILE)
    if not os.path.exists(path):
        try:
            with open(path, "w", encoding="utf-8") as f:
                f.write(DEFAULT_CRAFT_TEXT)
        except OSError as e:
            print("Không tạo được", CRAFT_FILE, e)
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
    except Exception as e:
        print(f"{CRAFT_FILE} bị lỗi ({e}) - dùng công thức mặc định")
        data = json.loads(DEFAULT_CRAFT_TEXT)

    sheet = SPR["tiles_sheet"]
    BLOCK_DIG.clear()
    BLOCK_SPR.clear()
    BLOCK_TOOL.clear()
    TOOL_DEF.clear()
    RECIPES.clear()
    for k in [k for k in ITEM_ICON if k not in ("stump", "stone")]:
        del ITEM_ICON[k]
    for k in [k for k in SPR if k.startswith(("blk_", "itm_"))]:
        del SPR[k]
    ICON_CACHE.clear()

    items_sheet = SPR["items_sheet"]
    for name, t in data.get("tools", {}).items():
        try:
            r, c = t["icon"]
            if not (0 <= r < 4 and 0 <= c < 8):
                raise ValueError("icon phải nằm trong hàng 0..3, cột 0..7")
            SPR["itm_" + name] = items_sheet.subsurface((c * 32, r * 32, 32, 32)).copy()
            ITEM_ICON[name] = "itm_" + name
            ITEM_NAME[name] = str(t.get("name", name))
            ty = str(t.get("type", name))
            TOOL_DEF[name] = {"type": ty, "speed": max(1.0, float(t.get("speed", 2.0))),
                              "attack": int(t.get("attack", ATTACK_BONUS.get(ty, 1))),
                              "pillar": int(t.get("pillar", PILLAR_DMG.get(ty, 2)))}
        except Exception as e:
            print(f"Bỏ qua dụng cụ '{name}': {e}")

    blocks = data.get("blocks", {})
    if "wood" not in blocks:                      # nút Craft cần khối gỗ
        blocks["wood"] = {"name": "Wood", "sprite": "b_wood", "dig_time": 3.0}
    for name, b in blocks.items():
        try:
            if "tile" in b:
                r, c = b["tile"]
                if not (0 <= r < 5 and 0 <= c < 5):
                    raise ValueError("tile phải nằm trong 0..4")
                img = sheet.subsurface((c * 32, r * 32, 32, 32))
                spr = pygame.transform.scale(img, (TILE, TILE))
            elif "image" in b:
                img = pygame.image.load(os.path.join(base, b["image"])).convert_alpha()
                spr = pygame.transform.scale(img, (TILE, TILE))
            elif b.get("sprite") in SPR:
                spr = SPR[b["sprite"]]
            else:
                raise ValueError("thiếu tile / image / sprite")
        except Exception as e:
            print(f"Bỏ qua khối '{name}': {e}")
            continue
        key = b.get("sprite") if "sprite" in b and b["sprite"] in SPR else "blk_" + name
        SPR[key] = spr
        BLOCK_SPR[name] = key
        ITEM_ICON[name] = key
        ITEM_NAME[name] = str(b.get("name", name))
        BLOCK_DIG[name] = (name, max(0.5, float(b.get("dig_time", 3.0))))
        BLOCK_TOOL[name] = str(b.get("tool", "pickaxe"))

    register_farm()
    for rec in data.get("recipes", []):
        try:
            ins = [(str(k), int(v)) for k, v in rec["inputs"].items()]
            out, cnt = str(rec["output"]), int(rec.get("count", 1))
            bad = [k for k, _ in ins if k not in ITEM_ICON or k in TOOL_DEF] + ([out] if out not in ITEM_ICON else [])
            if bad or not ins or cnt < 1 or any(n < 1 for _, n in ins):
                raise ValueError("vật không tồn tại: " + ", ".join(bad) if bad else "số lượng sai")
            RECIPES.append({"inputs": ins, "output": out, "count": cnt})
        except Exception as e:
            print("Bỏ qua công thức:", rec, "-", e)


def register_farm():
    """Cắt sprite cây trồng, đăng ký hạt giống và nông sản như vật phẩm."""
    cells = SPR["farm_cells"]
    cs = {}
    for i, n in enumerate(FARM_ORDER):
        part = cells.subsurface((i * FARM_CELL, 0, FARM_CELL, FARM_CELL)).copy()
        cs[n] = pygame.transform.scale(part, (TILE, TILE))
    for i in range(3):
        SPR["soil_%d" % i] = cs["soil%d" % i]
    icons = SPR["farm_icons"]
    SEED_OF.clear()
    for i, (k, d) in enumerate(CROP_DEF.items()):
        for st, cn in enumerate(d["stages"]):
            SPR["crop_%s_%d" % (k, st)] = cs[cn]
        SPR["seedicon_" + k] = icons.subsurface((i * 32, 0, 32, 32)).copy()
        SPR["cropicon_" + k] = icons.subsurface(((5 + i) * 32, 0, 32, 32)).copy()
        ITEM_ICON[d["seed"]] = "seedicon_" + k
        ITEM_NAME[d["seed"]] = d["name"] + " Seed"
        ITEM_ICON[d["item"]] = "cropicon_" + k
        ITEM_NAME[d["item"]] = d["name"]
        SEED_OF[d["seed"]] = k


def crop_stage(c):
    d = CROP_DEF[c["type"]]
    return min(len(d["stages"]) - 1, int(c["age"] / d["time"]))


def crop_mature(c):
    return crop_stage(c) == len(CROP_DEF[c["type"]]["stages"]) - 1


def held_tool(hotbar):
    """Dụng cụ đang cầm trên tay (ô đang chọn trong hotbar), không có thì None."""
    it = hotbar.items[hotbar.selected]
    return it if it in TOOL_DEF else None


def tool_speed(hotbar, dropped):
    """Chỉ dụng cụ đang CẦM mới làm đào nhanh. Cuốc (hoe) đào được mọi thứ."""
    need = DROP_TOOL.get(dropped) or BLOCK_TOOL.get(dropped)
    d = TOOL_DEF.get(held_tool(hotbar))
    if d and (d["type"] == need or d["type"] == "hoe"):
        return d["speed"]
    return 1.0


def tool_attack(hotbar):
    """Sát thương lên quái: tay không = ATTACK_DMG, cầm dụng cụ thì cộng thêm."""
    held = held_tool(hotbar)
    return ATTACK_DMG + (TOOL_DEF[held]["attack"] if held else 0)


def item_icon(item, size):
    key = (item, size)
    if key not in ICON_CACHE:
        img = SPR[ITEM_ICON[item]]
        w, h = img.get_size()
        k = size / max(w, h)
        ICON_CACHE[key] = pygame.transform.scale(img, (max(1, int(w * k)), max(1, int(h * k))))
    return ICON_CACHE[key]


# Vùng cắt (x, y, w, h) trong tile 64x64
CORNER = {
    (-1, -1): (0, 0, H, H),
    (1, -1): (H, 0, H, H),
    (-1, 1): (0, H, H, H),
    (1, 1): (H, H, H, H),
}
FULL = (Q, Q, H, H)


def draw_cell(surf, blob, notch, test, ter, tx, ty):
    """Ghép mỗi ô từ 4 phần tư: góc ngoài, cạnh, góc trong hoặc ô đầy."""
    for qy in (-1, 1):
        for qx in (-1, 1):
            h = test(ter[(tx + qx, ty)])
            v = test(ter[(tx, ty + qy)])
            d = test(ter[(tx + qx, ty + qy)])
            if h and v:
                # Góc lõm (d trống) cũng dùng ô đầy: sprite notch cắt một hình quạt
                # bán kính ~16px nên lệch với cạnh thẳng của ô bên cạnh -> gây "răng cưa" ở góc.
                src, area = blob, FULL
            elif h:   # thiếu ô lân cận theo chiều dọc -> cạnh trên/dưới
                src, area = blob, (Q, 0 if qy < 0 else H, H, H)
            elif v:   # thiếu ô lân cận theo chiều ngang -> cạnh trái/phải
                src, area = blob, (0 if qx < 0 else H, Q, H, H)
            else:
                src, area = blob, CORNER[(qx, qy)]
            dest = (tx * TILE + (0 if qx < 0 else H), ty * TILE + (0 if qy < 0 else H))
            surf.blit(src, dest, area)


def put(surf, name, gx, gy, px, py, salt=0):
    img = SPR[name]
    w, h = img.get_size()
    x = px + 2 + int(hash2(gx, gy, SEED + 3 + salt) * (TILE - w - 4))
    y = py + 2 + int(hash2(gx, gy, SEED + 4 + salt) * (TILE - h - 4))
    surf.blit(img, (x, y))


def deco_at(gx, gy):
    """Danh sách (tên sprite, salt) trang trí ở ô (gx, gy); rỗng nếu không có."""
    t = terrain(gx, gy)
    for dy in (-1, 0, 1):
        for dx in (-1, 0, 1):
            if terrain(gx + dx, gy + dy) != t:
                return []
    r = hash2(gx, gy, SEED + 7)
    pick = hash2(gx, gy, SEED + 9)
    if t == GRASS:
        if r < 0.05:
            return [(FLOWERS[int(hash2(gx, gy, SEED + 20 + i) * len(FLOWERS))], 10 * (i + 1)) for i in range(3)]
        if r < 0.065:
            return [("g_mound", 0)]
        if r < 0.08:
            return [("g_stones", 0)]
        if r < 0.11:      # gốc cây hơi nhiều hơn để dễ gom đủ 4
            return [("g_stump", 0)]
    elif t == SAND:
        if r < 0.06:
            return [(PEBBLES[int(pick * len(PEBBLES))], 0)]
        if r < 0.07:
            return [("s_mound", 0)]
        if r < 0.08:
            return [("s_stones", 0)]
        if r < 0.09:
            return [("s_log", 0)]
    else:
        if r < 0.03:
            return [("w_lily", 0)]
        if r < 0.05:
            return [("w_reeds0" if pick < 0.5 else "w_reeds1", 0)]
        if r < 0.06:
            return [("w_stones", 0)]
        if r < 0.065:
            return [("w_mound", 0)]
        if r < 0.07:
            return [("w_log", 0)]
    return []


def decorate(surf, bx, by, tx, ty):
    gx, gy = bx + tx, by + ty
    if (gx, gy) in REMOVED:
        return
    for name, salt in deco_at(gx, gy):
        put(surf, name, gx, gy, tx * TILE, ty * TILE, salt=salt)


def tile_object(gx, gy):
    """Vật đào được ở ô: ("block", loại) / ("deco", tên) / None."""
    if (gx, gy) in CROPS:
        return "crop", (gx, gy)
    if (gx, gy) in BLOCKS:
        return "block", BLOCKS[(gx, gy)]
    if (gx, gy) in REMOVED:
        return None
    for name, _ in deco_at(gx, gy):
        if name in MINEABLE:
            return "deco", name
    return None


def dig_info(obj):
    kind, name = obj
    if kind == "crop":                  # chín = nông sản, chưa chín = nhổ lên lấy lại hạt
        c = CROPS[name]
        d = CROP_DEF[c["type"]]
        return (d["item"] if crop_mature(c) else d["seed"]), 0.6
    return BLOCK_DIG[name] if kind == "block" else MINEABLE[name]


# Lớp địa hình, vẽ từ dưới lên trên (nền là cỏ)
LAYERS = [
    ("sand", lambda t: t != GRASS),    # cát, và nước nằm trên cát
    ("water", lambda t: t == WATER),
]


def build_chunk(cx, cy):
    bx, by = cx * CHUNK, cy * CHUNK
    ter = {}
    for ty in range(-1, CHUNK + 1):
        for tx in range(-1, CHUNK + 1):
            ter[(tx, ty)] = terrain(bx + tx, by + ty)

    surf = pygame.Surface((CHUNK * TILE, CHUNK * TILE)).convert()
    surf.fill(GRASS_COLOR)

    for name, test in LAYERS:
        blob, notch = SPR[name + "_blob"], SPR[name + "_notch"]
        for ty in range(CHUNK):
            for tx in range(CHUNK):
                if test(ter[(tx, ty)]):
                    draw_cell(surf, blob, notch, test, ter, tx, ty)

    for ty in range(CHUNK):
        for tx in range(CHUNK):
            decorate(surf, bx, by, tx, ty)
    for (gx, gy) in TILLED:                    # đất đã cày
        tx, ty = gx - bx, gy - by
        if 0 <= tx < CHUNK and 0 <= ty < CHUNK:
            surf.blit(SPR["soil_%d" % min(2, int(hash2(gx, gy, SEED + 5) * 3))], (tx * TILE, ty * TILE))
    # vùng hắc ám: tô tối vào nền chunk (vẽ 1 lần, được cache) thay vì vẽ lại mỗi frame
    x0, y0 = bx * TILE, by * TILE
    for z in zones_in_rect(x0, y0, x0 + CHUNK * TILE, y0 + CHUNK * TILE):
        R = z[2] * TILE
        surf.blit(_zone_surface(z[2]), (int((z[0] + 0.5) * TILE - R - 4 - x0), int((z[1] + 0.5) * TILE - R - 4 - y0)))
    return surf


# ---------- Hotbar ----------
class Hotbar:
    def __init__(self):
        self.items = [None] * HOTBAR_N   # mỗi ô: tên vật ("stump", "stone", "wood", "cobblestone"...) hoặc None
        self.counts = {}
        self.selected = 0
        self._cache = {}
        self._font = None

    @property
    def tools(self):
        """Dụng cụ đang nằm trong hotbar (rìu, cúp...). Vứt đi là mất tác dụng."""
        return {i for i in self.items if i in TOOL_DEF}

    def count(self, item):
        return self.counts.get(item, 0)

    def add(self, item, n=1):
        if item in self.counts:
            self.counts[item] += n
            return True
        if None in self.items:
            self.items[self.items.index(None)] = item
            self.counts[item] = n
            return True
        return False

    def remove(self, item, n=1):
        self.counts[item] = self.counts.get(item, 0) - n
        if self.counts[item] <= 0:
            self.counts.pop(item, None)
            if item in self.items:
                self.items[self.items.index(item)] = None

    def dump(self):
        return {"items": self.items, "counts": self.counts, "selected": self.selected}

    def load(self, d):
        if not d:
            return
        items = list(d.get("items", []))[:HOTBAR_N]
        items += [None] * (HOTBAR_N - len(items))
        self.items = [i if i in ITEM_ICON else None for i in items]
        self.counts = {k: int(v) for k, v in d.get("counts", {}).items()
                       if k in ITEM_ICON and k in self.items and int(v) > 0}
        self.items = [i if i in self.counts else None for i in self.items]
        for t in d.get("tools", []):           # file lưu cũ: dụng cụ nằm riêng -> chuyển vào hotbar
            if t in TOOL_DEF and t not in self.counts:
                self.add(t)
        self.selected = min(max(int(d.get("selected", 0)), 0), HOTBAR_N - 1)

    def layout(self, sw, sh):
        """Trả về (ảnh đã scale, x, y, scale)."""
        safe_x = int(sw * SAFE_X)
        safe_b = int(sh * SAFE_Y)
        target_w = int(min((sw - 2 * safe_x) * 0.9, 380))
        if target_w not in self._cache:
            scale = target_w / BAR_W
            img = pygame.transform.smoothscale(SPR["ui_hotbar"], (target_w, int(BAR_H * scale)))
            self._cache[target_w] = (img, scale)
        img, scale = self._cache[target_w]
        x = (sw - img.get_width()) // 2
        y = sh - safe_b - img.get_height() - 10
        return img, x, y, scale

    def slot_rect(self, i, x, y, scale):
        sx = x + (SLOT_X0 + SLOT_PITCH * i) * scale
        sy = y + SLOT_Y0 * scale
        return int(sx), int(sy), int(SLOT_W * scale), int(SLOT_H * scale)

    def covers(self, px, py, sw, sh):
        img, x, y, scale = self.layout(sw, sh)
        return x <= px < x + img.get_width() and y <= py < y + img.get_height()

    def slot_at(self, px, py, sw, sh):
        """Ô nào được chạm tại (px, py)? Không có thì trả về None."""
        img, x, y, scale = self.layout(sw, sh)
        if not (x <= px < x + img.get_width() and y <= py < y + img.get_height()):
            return None
        for i in range(HOTBAR_N):
            rx, ry, rw, rh = self.slot_rect(i, x, y, scale)
            pad = int(scale * 1.5)
            if rx - pad <= px < rx + rw + pad and ry - pad <= py < ry + rh + pad:
                return i
        return None

    def draw(self, screen):
        sw, sh = screen.get_size()
        img, x, y, scale = self.layout(sw, sh)
        if self._font is None:
            self._font = pygame.font.Font(None, 22)
        screen.blit(img, (x, y))
        for i, item in enumerate(self.items):
            if item is not None:
                rx, ry, rw, rh = self.slot_rect(i, x, y, scale)
                icon = item_icon(item, min(rw, rh) - 4)
                screen.blit(icon, (rx + (rw - icon.get_width()) // 2, ry + (rh - icon.get_height()) // 2))
                n = self._font.render(str(self.counts[item]), True, (255, 255, 255))
                sh_ = self._font.render(str(self.counts[item]), True, (0, 0, 0))
                tx, ty = rx + rw - n.get_width() - 1, ry + rh - n.get_height() + 1
                screen.blit(sh_, (tx + 1, ty + 1))
                screen.blit(n, (tx, ty))
        # khung chọn ô
        rx, ry, rw, rh = self.slot_rect(self.selected, x, y, scale)
        pygame.draw.rect(screen, (255, 255, 255), (rx - 2, ry - 2, rw + 4, rh + 4), 4)
        pygame.draw.rect(screen, (255, 200, 40), (rx - 1, ry - 1, rw + 2, rh + 2), 2)

    def top(self, sw, sh):
        return self.layout(sw, sh)[2]


def solid_at(x, y):
    gx, gy = int(math.floor(x / TILE)), int(math.floor(y / TILE))
    if (gx, gy) in BLOCKS:      # khối gỗ đã đặt chặn đường
        return True
    if is_pillar(gx, gy):       # trụ hắc chặn đường
        return True
    return terrain(gx, gy) == WATER


def blocked(x, y):
    """Hộp va chạm ở chân nhân vật; nước là vật cản."""
    return (
        solid_at(x - HALF_W, y)
        or solid_at(x + HALF_W, y)
        or solid_at(x - HALF_W, y - BOX_H)
        or solid_at(x + HALF_W, y - BOX_H)
    )


def find_spawn():
    for r in range(0, 40):
        for ty in range(-r, r + 1):
            for tx in range(-r, r + 1):
                if max(abs(tx), abs(ty)) != r:
                    continue
                if all(
                    terrain(tx + dx, ty + dy) == GRASS
                    for dx in (-1, 0, 1)
                    for dy in (-1, 0, 1)
                ):
                    return (tx + 0.5) * TILE, (ty + 0.5) * TILE
    return 0.0, 0.0


# ---------- Vùng hắc ám ----------
@lru_cache(maxsize=None)
def _zone_of_cell(cx, cy, seed):
    if hash2(cx, cy, seed + 777) > ZONE_CHANCE:
        return None
    gx = cx * ZONE_CELL + 6 + int(hash2(cx, cy, seed + 11) * (ZONE_CELL - 12))
    gy = cy * ZONE_CELL + 6 + int(hash2(cx, cy, seed + 13) * (ZONE_CELL - 12))
    if math.hypot(gx, gy) < ZONE_NEAR_ORIGIN or terrain(gx, gy) != GRASS:
        return None
    return gx, gy, 6 + int(hash2(cx, cy, seed + 17) * 3)     # (ô trụ x, ô trụ y, bán kính theo ô)


def zone_of_cell(cx, cy):
    """Vùng hắc ám còn sống của ô lưới (cx, cy); trụ đã phá thì coi như không có."""
    z = _zone_of_cell(cx, cy, SEED)
    return None if (z is None or (z[0], z[1]) in DEAD_PILLARS) else z


def zones_in_rect(x0, y0, x1, y1):
    """Các vùng hắc ám còn sống có thể chạm vào hình chữ nhật (toạ độ pixel)."""
    m = 9
    c0x, c1x = int(math.floor((x0 / TILE - m) / ZONE_CELL)), int(math.floor((x1 / TILE + m) / ZONE_CELL))
    c0y, c1y = int(math.floor((y0 / TILE - m) / ZONE_CELL)), int(math.floor((y1 / TILE + m) / ZONE_CELL))
    out = []
    for cy in range(c0y, c1y + 1):
        for cx in range(c0x, c1x + 1):
            z = zone_of_cell(cx, cy)
            if z:
                out.append(z)
    return out


def zones_near(px, py, rng):
    return [z for z in zones_in_rect(px - rng, py - rng, px + rng, py + rng)
            if math.hypot((z[0] + 0.5) * TILE - px, (z[1] + 0.5) * TILE - py) <= rng]


def is_pillar(gx, gy):
    z = zone_of_cell(gx // ZONE_CELL, gy // ZONE_CELL)
    return z is not None and z[0] == gx and z[1] == gy


# ---------- Giao diện kiểu pixel (xanh đậm + nút cam/xanh/đỏ) ----------
UI_COL = {"orange": (232, 138, 24), "green": (52, 170, 70), "red": (200, 40, 52),
          "blue": (36, 120, 214), "grey": (84, 90, 102)}


def draw_text(screen, font, text, center, color=(255, 255, 255), shadow=(0, 0, 0)):
    img = font.render(text, True, color)
    rc = img.get_rect(center=center)
    screen.blit(font.render(text, True, shadow), rc.move(2, 2))
    screen.blit(img, rc)


def ui_panel(screen, r, fill=(12, 26, 62), border=(52, 120, 200)):
    pygame.draw.rect(screen, (4, 10, 28), r.inflate(10, 10), border_radius=8)
    pygame.draw.rect(screen, border, r.inflate(5, 5), border_radius=6)
    pygame.draw.rect(screen, fill, r, border_radius=5)
    pygame.draw.rect(screen, (26, 56, 118), r.inflate(-10, -10), 1, border_radius=3)


def ui_button(screen, r, text, font, color="orange", enabled=True):
    c = UI_COL[color if enabled else "grey"]
    light = tuple(min(255, v + 45) for v in c)
    dark = tuple(int(v * 0.55) for v in c)
    pygame.draw.rect(screen, (28, 16, 8), r.inflate(4, 4), border_radius=6)
    pygame.draw.rect(screen, dark, r, border_radius=5)
    top = pygame.Rect(r.x + 2, r.y + 2, r.w - 4, r.h - 6)
    pygame.draw.rect(screen, c, top, border_radius=4)
    pygame.draw.line(screen, light, (top.x + 3, top.y + 1), (top.right - 4, top.y + 1), 2)
    draw_text(screen, font, text, top.center, (255, 255, 255) if enabled else (170, 175, 185))


# ---------- Lưu / tải ----------
def _save_dirs():
    return [os.path.dirname(os.path.abspath(__file__)), os.getcwd(), os.path.expanduser("~")]


def find_save():
    for d in _save_dirs():
        p = os.path.join(d, SAVE_NAME)
        if os.path.isfile(p):
            return p
    return None


def set_seed(value):
    global SEED
    SEED = int(value)
    terrain.cache_clear()


def parse_seed(text):
    text = text.strip()
    if not text:
        return random.randint(1, 999999999)
    if text.isdigit():
        return int(text[:9])
    return zlib.crc32(text.encode("utf-8")) % 1000000000


def save_game(px, py, hotbar, hp=None):
    data = {"version": 1, "seed": SEED, "pos": [px, py], "hotbar": hotbar.dump(),
            "hp": HP_MAX if hp is None else round(float(hp), 2),
            "hunger": round(HUNGER_NOW[0], 2),
            "blocks": [[x, y, n] for (x, y), n in BLOCKS.items()],
            "removed": [[x, y] for (x, y) in REMOVED],
            "dead_pillars": [[x, y] for (x, y) in DEAD_PILLARS],
            "tilled": [[x, y] for (x, y) in TILLED],
            "crops": [[x, y, c["type"], round(c["age"], 1)] for (x, y), c in CROPS.items()]}
    if sys.platform == "emscripten":
        from platform import window
        window.localStorage.setItem(SAVE_NAME, json.dumps(data))
        return True
    for d in _save_dirs():
        try:
            path = os.path.join(d, SAVE_NAME)
            with open(path + ".tmp", "w") as f:
                json.dump(data, f)
            os.replace(path + ".tmp", path)
            return True
        except OSError:
            continue
    return False


def _read_save():
    if sys.platform == "emscripten":
        from platform import window
        try:
            d = json.loads(str(window.localStorage.getItem(SAVE_NAME)))
            int(d["seed"])
            return d
        except (ValueError, KeyError, TypeError):
            return None
    path = find_save()
    if path is None:
        return None
    try:
        with open(path) as f:
            d = json.load(f)
        int(d["seed"])
        return d
    except (OSError, ValueError, KeyError, TypeError):
        return None


def save_info():
    d = _read_save()
    return int(d["seed"]) if d else None


def load_game():
    d = _read_save()
    if d is None:
        return None
    try:
        set_seed(d["seed"])
        BLOCKS.clear()
        BLOCKS.update({(int(x), int(y)): n for x, y, n in d.get("blocks", []) if n in BLOCK_DIG})
        REMOVED.clear()
        REMOVED.update((int(x), int(y)) for x, y in d.get("removed", []))
        DEAD_PILLARS.clear()
        DEAD_PILLARS.update((int(x), int(y)) for x, y in d.get("dead_pillars", []))
        PILLAR_HURT.clear()
        TILLED.clear()
        TILLED.update((int(x), int(y)) for x, y in d.get("tilled", []))
        CROPS.clear()
        for x, y, t, age in d.get("crops", []):
            if t in CROP_DEF:
                CROPS[(int(x), int(y))] = {"type": t, "age": float(age)}
        pos = d.get("pos")
        return {"pos": (float(pos[0]), float(pos[1])) if pos else None, "hotbar": d.get("hotbar"),
                "hp": d.get("hp"), "hunger": d.get("hunger")}
    except (ValueError, TypeError, KeyError, IndexError):
        return None


# ---------- Menu mở đầu ----------
async def run_menu(screen, clock, title_font, font, small):
    """Trả về ("new", seed) hoặc ("continue", None)."""
    mode = "main"
    seed_text = ""
    bg_cache = {}
    t = 0.0
    saved_seed = save_info()
    chunk_px = CHUNK * TILE
    while True:
        dt = min(clock.tick(60) / 1000.0, 0.05)
        await asyncio.sleep(0)
        t += dt
        sw, sh = screen.get_size()
        ux, uy = int(sw * SAFE_X), int(sh * SAFE_Y)
        ur = pygame.Rect(ux, uy, sw - 2 * ux, sh - 2 * uy)
        s = min(1.0, ur.h / 380)

        def S(v):
            return max(1, int(v * s))

        def layout(mode):
            pw = min(ur.w - 10, S(420))
            panel = pygame.Rect(0, 0, pw, S(310) if mode == "main" else S(362))
            panel.center = ur.center
            R = {}
            if mode == "main":
                bw, bh = pw - S(60), S(48)
                x, y0 = panel.centerx - bw // 2, panel.top + S(88)
                for i, name in enumerate(("continue", "new", "quit")):
                    R[name] = pygame.Rect(x, y0 + i * (bh + S(12)), bw, bh)
            else:
                R["field"] = pygame.Rect(panel.left + S(20), panel.top + S(58), pw - S(40), S(44))
                cw, ch = (pw - S(40) - 2 * S(8)) // 3, S(38)
                labels = ["1", "2", "3", "4", "5", "6", "7", "8", "9", "RANDOM", "0", "<-"]
                R["pad"] = [(lab, pygame.Rect(panel.left + S(20) + (i % 3) * (cw + S(8)),
                                              panel.top + S(112) + (i // 3) * (ch + S(6)), cw, ch))
                            for i, lab in enumerate(labels)]
                hw = (pw - S(40) - S(12)) // 2
                R["back"] = pygame.Rect(panel.left + S(20), panel.top + S(300), hw, S(44))
                R["start"] = pygame.Rect(panel.right - S(20) - hw, panel.top + S(300), hw, S(44))
            return pw, panel, R

        pw, panel, R = layout(mode)

        for event in pygame.event.get():
            if event.type == pygame.QUIT:
                pygame.quit()
                sys.exit()
            elif event.type == pygame.KEYDOWN:
                if mode == "new":
                    if event.key == pygame.K_ESCAPE:
                        mode = "main"
                    elif event.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
                        return "new", parse_seed(seed_text)
                    elif event.key == pygame.K_BACKSPACE:
                        seed_text = seed_text[:-1]
                    elif event.unicode and event.unicode.isalnum() and len(seed_text) < 16:
                        seed_text += event.unicode
                elif event.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
                    if saved_seed is not None:
                        return "continue", None
                    mode = "new"
            elif event.type == pygame.MOUSEBUTTONDOWN and event.button == 1:
                pos = event.pos
                if mode == "main":
                    if R["continue"].collidepoint(pos) and saved_seed is not None:
                        return "continue", None
                    elif R["new"].collidepoint(pos):
                        mode = "new"
                    elif R["quit"].collidepoint(pos):
                        pygame.quit()
                        sys.exit()
                elif R["back"].collidepoint(pos):
                    mode = "main"
                elif R["start"].collidepoint(pos):
                    return "new", parse_seed(seed_text)
                elif R["field"].collidepoint(pos):
                    try:
                        pygame.key.start_text_input()    # bật bàn phím ảo nếu có
                    except Exception:
                        pass
                else:
                    for lab, r in R["pad"]:
                        if r.collidepoint(pos):
                            if lab == "RANDOM":
                                seed_text = str(random.randint(1, 999999999))
                            elif lab == "<-":
                                seed_text = seed_text[:-1]
                            elif len(seed_text) < 16:
                                seed_text += lab

        pw, panel, R = layout(mode)   # mode có thể vừa đổi trong lúc xử lý sự kiện

        # nền: thế giới trôi chậm
        cam_x = int(t * 30)
        if len(bg_cache) > 40:
            bg_cache.clear()
        for cy in range(0, sh // chunk_px + 2):
            for cx in range(cam_x // chunk_px, (cam_x + sw) // chunk_px + 1):
                if (cx, cy) not in bg_cache:
                    bg_cache[(cx, cy)] = build_chunk(cx, cy)
                screen.blit(bg_cache[(cx, cy)], (cx * chunk_px - cam_x, cy * chunk_px))
        ov = pygame.Surface((sw, sh), pygame.SRCALPHA)
        ov.fill((0, 0, 0, 110))
        screen.blit(ov, (0, 0))

        ui_panel(screen, panel)
        if mode == "main":
            draw_text(screen, title_font, "INFINITE WORLD", (panel.centerx, panel.top + S(40)), (255, 200, 60))
            ui_button(screen, R["continue"], "CONTINUE", font, "green", saved_seed is not None)
            ui_button(screen, R["new"], "NEW WORLD", font, "orange")
            ui_button(screen, R["quit"], "QUIT", font, "red")
            cap = f"Saved world - seed {saved_seed}" if saved_seed is not None else "No saved world yet"
            draw_text(screen, small, cap, (panel.centerx, panel.bottom - S(24)), (150, 190, 255))
        else:
            draw_text(screen, font, "NEW WORLD", (panel.centerx, panel.top + S(22)), (255, 200, 60))
            draw_text(screen, small, "SEED  (empty = random)", (panel.centerx, panel.top + S(46)), (150, 190, 255))
            ui_panel(screen, R["field"], fill=(6, 14, 36))
            if seed_text:
                shown = seed_text + ("|" if int(t * 2) % 2 == 0 else "")
                draw_text(screen, font, shown, R["field"].center)
            else:
                draw_text(screen, font, "random", R["field"].center, (110, 120, 150))
            for lab, r in R["pad"]:
                col = "orange" if lab == "RANDOM" else ("red" if lab == "<-" else "blue")
                ui_button(screen, r, lab, small if lab == "RANDOM" else font, col)
            ui_button(screen, R["back"], "BACK", font, "orange")
            ui_button(screen, R["start"], "START", font, "green")
        pygame.display.flip()


# ---------- Menu tạm dừng trong game ----------
def menu_btn_rect(sw, sh):
    r = craft_btn_rect(sw, sh)
    return r.move(-(r.w + 8), 0)


def pause_rects(sw, sh):
    w, h = min(300, sw - 20), 232
    panel = pygame.Rect(0, 0, w, h)
    panel.center = (sw // 2, sh // 2 - 20)
    bw, bh = w - 60, 46
    x = panel.centerx - bw // 2
    resume = pygame.Rect(x, panel.top + 58, bw, bh)
    save_b = pygame.Rect(x, panel.top + 58 + bh + 10, bw, bh)
    quit_b = pygame.Rect(x, panel.top + 58 + 2 * (bh + 10), bw, bh)
    return panel, resume, save_b, quit_b


def draw_pause(screen, font):
    sw, sh = screen.get_size()
    panel, resume, save_b, quit_b = pause_rects(sw, sh)
    ui_panel(screen, panel)
    draw_text(screen, font, "PAUSED", (panel.centerx, panel.top + 30), (255, 200, 60))
    ui_button(screen, resume, "RESUME", font, "green")
    ui_button(screen, save_b, "SAVE", font, "blue")
    ui_button(screen, quit_b, "SAVE & MENU", font, "orange")


# ---------- Giao diện chế tạo ----------
def craft_btn_rect(sw, sh):
    size = 64
    return pygame.Rect(sw - int(sw * SAFE_X) - size - 8, int(sh * SAFE_Y) + 8, size, size)


CRAFT_ROW_H = 52


def craft_layout(sw, sh):
    w = min(460, sw - 20)
    rows = max(1, min(5, (sh - 190) // (CRAFT_ROW_H + 4)))
    h = 58 + rows * (CRAFT_ROW_H + 4) + 52
    panel = pygame.Rect((sw - w) // 2, max(8, (sh - h) // 2 - 20), w, h)
    close = pygame.Rect(panel.right - 40, panel.top + 6, 34, 34)
    row_rects = [pygame.Rect(panel.left + 10, panel.top + 58 + i * (CRAFT_ROW_H + 4), w - 20, CRAFT_ROW_H)
                 for i in range(rows)]
    prev_b = pygame.Rect(panel.left + 10, panel.bottom - 44, 70, 36)
    next_b = pygame.Rect(panel.right - 80, panel.bottom - 44, 70, 36)
    return panel, row_rects, prev_b, next_b, close


def row_button(r):
    return pygame.Rect(r.right - 72, r.top + 7, 64, r.h - 14)


def craft_pages(rows):
    return max(1, (len(RECIPES) + rows - 1) // rows)


def can_craft(hotbar, rec):
    if rec["output"] in TOOL_DEF and rec["output"] in hotbar.tools:
        return False
    return all(hotbar.count(k) >= n for k, n in rec["inputs"])


def draw_craft_button(screen, small):
    r = craft_btn_rect(*screen.get_size())
    pygame.draw.rect(screen, (70, 45, 32), r, border_radius=12)
    pygame.draw.rect(screen, (255, 220, 150), r, 3, border_radius=12)
    ic = item_icon("wood", 34)
    screen.blit(ic, (r.centerx - ic.get_width() // 2, r.top + 6))
    t = small.render("Craft", True, (255, 255, 255))
    screen.blit(t, (r.centerx - t.get_width() // 2, r.bottom - t.get_height() - 4))


def draw_craft_panel(screen, hotbar, font, small, page):
    sw, sh = screen.get_size()
    panel, row_rects, prev_b, next_b, close = craft_layout(sw, sh)
    pages = craft_pages(len(row_rects))
    page = min(page, pages - 1)
    bg = pygame.Surface(panel.size, pygame.SRCALPHA)
    pygame.draw.rect(bg, (25, 25, 35, 240), bg.get_rect(), border_radius=14)
    screen.blit(bg, panel.topleft)
    pygame.draw.rect(screen, (255, 220, 150), panel, 3, border_radius=14)
    screen.blit(font.render("Crafting", True, (255, 255, 255)), (panel.left + 14, panel.top + 12))
    screen.blit(small.render("Recipes come from craft.json", True, (170, 170, 180)), (panel.left + 14, panel.top + 36))
    pygame.draw.rect(screen, (170, 50, 50), close, border_radius=8)
    pygame.draw.line(screen, (255, 255, 255), (close.left + 9, close.top + 9), (close.right - 9, close.bottom - 9), 3)
    pygame.draw.line(screen, (255, 255, 255), (close.left + 9, close.bottom - 9), (close.right - 9, close.top + 9), 3)

    for i, r in enumerate(row_rects):
        idx = page * len(row_rects) + i
        if idx >= len(RECIPES):
            break
        rec = RECIPES[idx]
        ok = can_craft(hotbar, rec)
        pygame.draw.rect(screen, (45, 45, 60), r, border_radius=8)
        x = r.left + 8
        for item, need in rec["inputs"]:
            have = hotbar.count(item)
            ic = item_icon(item, 28)
            screen.blit(ic, (x, r.centery - ic.get_height() // 2))
            t = small.render(f"{have}/{need}", True, (120, 230, 120) if have >= need else (240, 110, 110))
            screen.blit(t, (x + 30, r.centery - t.get_height() // 2))
            x += 32 + t.get_width() + 8
        pygame.draw.polygon(screen, (255, 255, 255), [(x, r.centery - 7), (x + 14, r.centery), (x, r.centery + 7)])
        x += 22
        oc = item_icon(rec["output"], 28)
        screen.blit(oc, (x, r.centery - oc.get_height() // 2))
        x += 32
        label = f"x{rec['count']} {ITEM_NAME.get(rec['output'], rec['output'])}"
        room = row_button(r).left - x - 6
        t = small.render(label, True, (255, 255, 255))
        if t.get_width() > room > 20:
            t = pygame.transform.smoothscale(t, (room, t.get_height()))
        screen.blit(t, (x, r.centery - t.get_height() // 2))
        btn = row_button(r)
        pygame.draw.rect(screen, (70, 170, 70) if ok else (90, 90, 90), btn, border_radius=8)
        pygame.draw.rect(screen, (255, 255, 255), btn, 2, border_radius=8)
        t = small.render("Craft", True, (255, 255, 255))
        screen.blit(t, (btn.centerx - t.get_width() // 2, btn.centery - t.get_height() // 2))

    for b, label, enabled in ((prev_b, "<", page > 0), (next_b, ">", page < pages - 1)):
        pygame.draw.rect(screen, (70, 110, 180) if enabled else (70, 70, 80), b, border_radius=8)
        t = font.render(label, True, (255, 255, 255))
        screen.blit(t, (b.centerx - t.get_width() // 2, b.centery - t.get_height() // 2))
    t = small.render(f"{page + 1}/{pages}", True, (255, 255, 255))
    screen.blit(t, (panel.centerx - t.get_width() // 2, prev_b.centery - t.get_height() // 2))


# ---------- Quái slime ----------
def spawn_slime(slimes, px, py):
    """Chỉ sinh quái bên trong một vùng hắc ám còn trụ, gần người chơi."""
    zs = zones_near(px, py, SPAWN_RANGE)
    random.shuffle(zs)
    for z in zs:
        if sum(1 for s in slimes if s["zone"][:2] == z[:2]) >= ZONE_SLIME_MAX:
            continue
        zcx, zcy = (z[0] + 0.5) * TILE, (z[1] + 0.5) * TILE
        for _ in range(8):
            a = random.uniform(0, math.tau)
            d = random.uniform(0, (z[2] - 1) * TILE)
            x, y = zcx + math.cos(a) * d, zcy + math.sin(a) * d
            if blocked(x, y) or math.hypot(x - px, y - py) < 220:
                continue
            slimes.append({"x": x, "y": y, "hp": SLIME_HP, "t": random.uniform(0, 6), "flash": 0.0,
                           "kx": 0.0, "ky": 0.0, "wt": 0.0, "dir": (0.0, 0.0), "zone": z})
            return


def update_slimes(slimes, ST, px, py, dt):
    """Cập nhật quái; trả về số máu người chơi bị mất trong frame này."""
    ST["spawn_t"] -= dt
    if ST["spawn_t"] <= 0:
        ST["spawn_t"] = random.uniform(*SLIME_SPAWN_EVERY)
        if len(slimes) < SLIME_MAX:
            spawn_slime(slimes, px, py)
    dmg = 0
    for s in slimes[:]:
        zx, zy, zr = s["zone"]
        if (zx, zy) in DEAD_PILLARS:            # trụ bị phá -> quái trong vùng tan biến
            slimes.remove(s)
            continue
        zcx, zcy = (zx + 0.5) * TILE, (zy + 0.5) * TILE
        lim = (zr - 0.5) * TILE                  # quái không đi quá vòng này
        dx, dy = px - s["x"], py - s["y"]
        d = math.hypot(dx, dy)
        if d > SLIME_DESPAWN:
            slimes.remove(s)
            continue
        s["t"] += dt
        s["flash"] = max(0.0, s["flash"] - dt)
        decay = max(0.0, 1.0 - 6.0 * dt)
        s["kx"] *= decay
        s["ky"] *= decay
        player_in = math.hypot(px - zcx, py - zcy) <= lim + 2 * TILE
        if player_in and d < SLIME_SIGHT and d > 1:
            mx_, my_ = dx / d * SLIME_SPEED, dy / d * SLIME_SPEED
        else:
            s["wt"] -= dt
            if s["wt"] <= 0:
                s["wt"] = random.uniform(1.0, 3.0)
                if random.random() < 0.7:
                    a = random.uniform(0, math.tau)
                    s["dir"] = (math.cos(a) * SLIME_WANDER, math.sin(a) * SLIME_WANDER)
                else:
                    s["dir"] = (0.0, 0.0)
            mx_, my_ = s["dir"]
        vx, vy = (mx_ + s["kx"]) * dt, (my_ + s["ky"]) * dt
        if not blocked(s["x"] + vx, s["y"]):
            s["x"] += vx
        if not blocked(s["x"], s["y"] + vy):
            s["y"] += vy
        ez = math.hypot(s["x"] - zcx, s["y"] - zcy)
        if ez > lim:                             # giữ quái trong vùng
            k = lim / ez
            s["x"], s["y"] = zcx + (s["x"] - zcx) * k, zcy + (s["y"] - zcy) * k
        if d < SLIME_HIT_DIST and ST["invuln"] <= 0:
            ST["invuln"] = HIT_COOLDOWN
            dmg += SLIME_DMG
            if d > 1:
                s["kx"], s["ky"] = -dx / d * SLIME_RECOIL, -dy / d * SLIME_RECOIL
    return dmg


def draw_slime(screen, s, ix, iy):
    if not _SLIME_SHADOW:
        sh_ = pygame.Surface((34, 12), pygame.SRCALPHA)
        pygame.draw.ellipse(sh_, (0, 0, 0, 70), (0, 0, 34, 12))
        _SLIME_SHADOW.append(sh_)
    x, y = int(s["x"] - ix), int(s["y"] - iy)
    screen.blit(_SLIME_SHADOW[0], (x - 17, y - 8))
    sq = math.sin(s["t"] * 6) * 0.12
    w, h = int(36 * (1 + sq)), int(28 * (1 - sq))
    body = pygame.Rect(x - w // 2, y - h - 2, w, h)
    flash = s["flash"] > 0
    pygame.draw.ellipse(screen, (255, 255, 255) if flash else (92, 200, 98), body)
    pygame.draw.ellipse(screen, (34, 110, 56), body, 2)
    pygame.draw.ellipse(screen, (170, 240, 170), (body.x + w // 5, body.y + h // 6, w // 4, h // 5))
    ey = body.y + h // 2 - 2
    for ex in (x - w // 6, x + w // 6):
        pygame.draw.circle(screen, (255, 255, 255), (ex, ey), 4)
        pygame.draw.circle(screen, (20, 30, 20), (ex, ey + 1), 2)
    if s["hp"] < SLIME_HP:
        bx, by = x - 15, body.y - 9
        pygame.draw.rect(screen, (0, 0, 0), (bx, by, 30, 6))
        pygame.draw.rect(screen, (220, 60, 60), (bx + 1, by + 1, int(28 * max(0, s["hp"]) / SLIME_HP), 4))


# ---------- Vẽ vùng hắc ám và trụ hắc ----------
ZONE_SURF = {}
_PILLAR = []


def _zone_surface(r):
    if r not in ZONE_SURF:
        R = r * TILE
        surf = pygame.Surface((2 * R + 8, 2 * R + 8), pygame.SRCALPHA)
        c = (R + 4, R + 4)
        band = TILE * 1.5
        steps = 6
        for i in range(steps):                  # mép mờ dần vào trong
            pygame.draw.circle(surf, (46, 8, 78, 26 + i * 14), c, int(R - i * band / steps))
        pygame.draw.circle(surf, (46, 8, 78, 26 + steps * 14), c, int(R - band))
        pygame.draw.circle(surf, (160, 70, 220, 190), c, R, 3)
        ZONE_SURF[r] = surf.convert_alpha()
    return ZONE_SURF[r]


def draw_zone(screen, z, ix, iy):
    surf = _zone_surface(z[2])
    R = z[2] * TILE
    screen.blit(surf, (int((z[0] + 0.5) * TILE - R - 4 - ix), int((z[1] + 0.5) * TILE - R - 4 - iy)))


def _pillar_sprites():
    if not _PILLAR:
        w, h = 64, 128
        p = pygame.Surface((w, h), pygame.SRCALPHA)
        pygame.draw.ellipse(p, (0, 0, 0, 90), (4, h - 18, 56, 16))
        pygame.draw.polygon(p, (36, 28, 52), [(8, h - 10), (56, h - 10), (52, h - 24), (12, h - 24)])
        pygame.draw.polygon(p, (62, 48, 86), [(12, h - 24), (52, h - 24), (50, h - 28), (14, h - 28)])
        pygame.draw.polygon(p, (44, 34, 64), [(18, h - 28), (46, h - 28), (42, 36), (22, 36)])
        pygame.draw.polygon(p, (68, 54, 94), [(18, h - 28), (30, h - 28), (28, 36), (22, 36)])
        pygame.draw.polygon(p, (26, 18, 40), [(38, h - 28), (46, h - 28), (42, 36), (36, 36)])
        pygame.draw.polygon(p, (62, 48, 88), [(20, 38), (44, 38), (40, 28), (24, 28)])
        for yy in (52, 70, 88, 106):
            pygame.draw.rect(p, (196, 96, 255), (29, yy, 6, 3))
            pygame.draw.rect(p, (150, 60, 210), (26, yy + 5, 12, 2))
        pygame.draw.polygon(p, (150, 56, 230), [(32, 2), (43, 14), (32, 26), (21, 14)])
        pygame.draw.polygon(p, (215, 150, 255), [(32, 2), (32, 26), (21, 14)])
        pygame.draw.polygon(p, (20, 8, 32), [(32, 2), (43, 14), (32, 26), (21, 14)], 2)
        hit = p.copy()
        hit.fill((120, 120, 120, 0), special_flags=pygame.BLEND_RGB_ADD)
        glow = pygame.Surface((90, 90), pygame.SRCALPHA)
        for i in range(8):
            pygame.draw.circle(glow, (170, 70, 255, 10 + i * 9), (45, 45), 44 - i * 5)
        _PILLAR.extend([p.convert_alpha(), hit.convert_alpha(), glow.convert_alpha()])
    return _PILLAR


def draw_pillar(screen, z, ix, iy):
    spr, hit, glow = _pillar_sprites()
    key = (z[0], z[1])
    cx = int((z[0] + 0.5) * TILE - ix)
    by = int((z[1] + 1) * TILE - 4 - iy)
    top = by - spr.get_height()
    pulse = (math.sin(pygame.time.get_ticks() / 300.0) + 1) / 2
    img = hit if PILLAR_FLASH.get(key, 0) > 0 else spr
    screen.blit(img, (cx - img.get_width() // 2, top))
    glow.set_alpha(int(110 + 110 * pulse))
    screen.blit(glow, (cx - glow.get_width() // 2, top + 14 - glow.get_height() // 2))
    hp = PILLAR_HURT.get(key)
    if hp is not None:
        bx, byy = cx - 24, top - 14
        pygame.draw.rect(screen, (0, 0, 0), (bx - 1, byy - 1, 50, 9), border_radius=3)
        pygame.draw.rect(screen, (170, 70, 230), (bx, byy, int(48 * max(0, hp) / PILLAR_HP), 7), border_radius=3)


# ---------- Thanh máu ----------
def _heart_surf(size, color):
    key = ("heart", size, color)
    if key in HP_CACHE:
        return HP_CACHE[key]
    S = size * 4
    big = pygame.Surface((S, S), pygame.SRCALPHA)

    def shape(col, g):
        r = int(S * 0.25 + g)
        pygame.draw.circle(big, col, (int(S * 0.30), int(S * 0.34)), r)
        pygame.draw.circle(big, col, (int(S * 0.70), int(S * 0.34)), r)
        pygame.draw.polygon(big, col, [(int(S * 0.06 - g), int(S * 0.42)), (int(S * 0.94 + g), int(S * 0.42)),
                                       (int(S * 0.5), int(S * 0.93 + g * 1.5))])

    shape((50, 12, 24), S * 0.05)
    shape(color, 0)
    pygame.draw.ellipse(big, (255, 255, 255, 210), (int(S * 0.17), int(S * 0.17), int(S * 0.16), int(S * 0.10)))
    surf = pygame.transform.smoothscale(big, (size, size))
    HP_CACHE[key] = surf
    return surf


def _hp_ticks(bw, bh):
    key = ("ticks", bw, bh)
    if key not in HP_CACHE:
        t = pygame.Surface((bw, bh), pygame.SRCALPHA)
        for i in range(1, HP_MAX):
            xx = int(bw * i / HP_MAX)
            pygame.draw.line(t, (30, 6, 14, 90), (xx, 3), (xx, bh - 4), 1)
        HP_CACHE[key] = t
    return HP_CACHE[key]


_HP_LAG = [None]


def draw_hp(screen, font, hp, dt=1 / 60):
    """Thanh máu: trái tim + thanh đỏ bo tròn, chia vạch theo từng máu, vệt trắng khi mất máu."""
    sw, sh = screen.get_size()
    s = 1.25 if sw >= 700 else 1.0
    bar_h = int(22 * s)
    bw = int(max(150, min(260, sw * 0.30)) * s)
    heart = int(36 * s)
    frac = max(0.0, min(1.0, hp / HP_MAX))

    lag = _HP_LAG[0]                      # vệt trắng chạy theo sau khi mất máu
    if lag is None or hp >= lag:
        lag = hp
    else:
        lag = max(hp, lag - 2.5 * dt)
    _HP_LAG[0] = lag
    lag_frac = max(0.0, min(1.0, lag / HP_MAX))

    low = 0 < frac <= 0.3
    pulse = (math.sin(pygame.time.get_ticks() / 140.0) + 1) / 2 if low else 0.0

    x = (sw - bw) // 2 + heart // 4       # căn giữa cả cụm (tim + thanh)
    y = int(sh * SAFE_Y) + 10 + max(0, (heart - bar_h) // 2)
    track = pygame.Rect(x, y, bw, bar_h)
    rad = bar_h // 2

    edge = (255, 235, 235) if not low else (255, int(110 + 120 * (1 - pulse)), int(110 + 120 * (1 - pulse)))
    pygame.draw.rect(screen, (10, 4, 8), track.inflate(8, 8), border_radius=rad + 4)
    pygame.draw.rect(screen, edge, track.inflate(6, 6), border_radius=rad + 3)
    pygame.draw.rect(screen, (38, 16, 24), track.inflate(2, 2), border_radius=rad + 1)

    if lag_frac > frac:
        w = max(bar_h, int(bw * lag_frac))
        pygame.draw.rect(screen, (255, 214, 214), (x, y, w, bar_h), border_radius=rad)
    if frac > 0:
        w = max(bar_h, int(bw * frac))
        pygame.draw.rect(screen, (178, 24, 46), (x, y, w, bar_h), border_radius=rad)
        pygame.draw.rect(screen, (222, 50, 68), (x + 2, y + 2, w - 4, bar_h * 2 // 3), border_radius=rad)
        hl_h = max(2, bar_h // 3)
        pygame.draw.rect(screen, (255, 130, 138), (x + 5, y + 3, w - 10, hl_h), border_radius=hl_h // 2)
    screen.blit(_hp_ticks(bw, bar_h), (x, y))

    txt = f"{int(math.ceil(hp))}/{HP_MAX}"
    cx, cy = track.centerx + heart // 6, track.centery
    for ox, oy in ((1, 1), (-1, 1), (1, -1), (-1, -1), (0, 2)):
        t = font.render(txt, True, (30, 6, 14))
        screen.blit(t, (cx - t.get_width() // 2 + ox, cy - t.get_height() // 2 + oy))
    t = font.render(txt, True, (255, 255, 255))
    screen.blit(t, (cx - t.get_width() // 2, cy - t.get_height() // 2))

    hs = heart + int(4 * s * pulse)
    hsurf = _heart_surf(hs, (235, 52, 72) if hp > 0 else (110, 110, 120))
    screen.blit(hsurf, (x - hs // 2 + 2, track.centery - hs // 2))


def draw_hunger(screen, font, hunger):
    """Thanh đói: nằm ngay dưới thanh máu, kiểu thanh vàng trong khung tối, icon đùi thịt."""
    sw, sh = screen.get_size()
    s = 1.25 if sw >= 700 else 1.0
    hp_h, heart = int(22 * s), int(36 * s)
    bw = int(max(150, min(260, sw * 0.30)) * s)
    bar_h = int(14 * s)
    x = (sw - bw) // 2 + heart // 4
    y = int(sh * SAFE_Y) + 10 + max(0, (heart - hp_h) // 2) + hp_h + 12
    frac = max(0.0, min(1.0, hunger / HUNGER_MAX))
    low = frac <= 0.25
    pulse = (math.sin(pygame.time.get_ticks() / 160.0) + 1) / 2 if low else 0.0
    track = pygame.Rect(x, y, bw, bar_h)
    rad = bar_h // 2
    edge = (255, 232, 190) if not low else (255, int(110 + 110 * (1 - pulse)), 60)
    pygame.draw.rect(screen, (10, 6, 4), track.inflate(8, 8), border_radius=rad + 4)
    pygame.draw.rect(screen, edge, track.inflate(6, 6), border_radius=rad + 3)
    pygame.draw.rect(screen, (40, 28, 16), track.inflate(2, 2), border_radius=rad + 1)
    if frac > 0:
        w = max(bar_h, int(bw * frac))
        pygame.draw.rect(screen, (206, 112, 8), (x, y, w, bar_h), border_radius=rad)
        pygame.draw.rect(screen, (250, 176, 30), (x + 2, y + 2, w - 4, bar_h * 2 // 3), border_radius=rad)
        hl_h = max(2, bar_h // 3)
        pygame.draw.rect(screen, (255, 228, 120), (x + 4, y + 2, w - 8, hl_h), border_radius=hl_h // 2)
    screen.blit(_hp_ticks(bw, bar_h), (x, y))
    size = int(30 * s)
    key = ("hungericon", size)
    if key not in HP_CACHE:
        HP_CACHE[key] = pygame.transform.scale(SPR["items_sheet"].subsurface((32, 96, 32, 32)).copy(), (size, size))
    screen.blit(HP_CACHE[key], (x - size // 2 + 2, track.centery - size // 2))


# ---------- Màn hình chết: chọn mất 2 thứ để hồi sinh ----------
def death_entries(hotbar):
    return [("i", n) for n in hotbar.items if n]


def death_layout(sw, sh, n):
    w = min(520, sw - 20)
    cell, gap = 56, 10
    cols = max(1, (w - 40 + gap) // (cell + gap))
    rows = max(1, (n + cols - 1) // cols)
    h = 118 + rows * (cell + gap) + 66
    panel = pygame.Rect((sw - w) // 2, max(8, (sh - h) // 2 - 10), w, h)
    used = min(max(n, 1), cols)
    gx = panel.centerx - (used * (cell + gap) - gap) // 2
    cells = [pygame.Rect(gx + (i % cols) * (cell + gap), panel.top + 112 + (i // cols) * (cell + gap), cell, cell)
             for i in range(n)]
    bw = (w - 60) // 2
    resp = pygame.Rect(panel.left + 20, panel.bottom - 56, bw, 44)
    menu = pygame.Rect(panel.right - 20 - bw, panel.bottom - 56, bw, 44)
    return panel, cells, resp, menu


def draw_death(screen, font, small, hotbar, sel):
    sw, sh = screen.get_size()
    if not _DEATH_FONT:
        _DEATH_FONT.append(pygame.font.Font(None, 54))
    veil = pygame.Surface((sw, sh), pygame.SRCALPHA)
    veil.fill((20, 0, 0, 170))
    screen.blit(veil, (0, 0))
    entries = death_entries(hotbar)
    need = min(DEATH_COST, len(entries))
    panel, cells, resp, menu = death_layout(sw, sh, len(entries))
    ui_panel(screen, panel)
    draw_text(screen, _DEATH_FONT[0], "YOU DIED", (panel.centerx, panel.top + 34), (240, 70, 70))
    if need:
        msg = f"Choose {need} to lose, then respawn  ({len(sel)}/{need})"
    else:
        msg = "You have nothing to lose"
    draw_text(screen, small, msg, (panel.centerx, panel.top + 76), (255, 220, 150))
    draw_text(screen, small, "The whole stack is lost", (panel.centerx, panel.top + 96), (150, 160, 190))
    for key, r in zip(entries, cells):
        picked = key in sel
        pygame.draw.rect(screen, (70, 30, 30) if picked else (45, 45, 60), r, border_radius=8)
        ic = item_icon(key[1], 38)
        screen.blit(ic, (r.centerx - ic.get_width() // 2, r.centery - ic.get_height() // 2 - 3))
        label = f"x{hotbar.count(key[1])}" if key[0] == "i" else "tool"
        t = small.render(label, True, (255, 255, 255))
        screen.blit(t, (r.centerx - t.get_width() // 2, r.bottom - t.get_height() - 1))
        if picked:
            pygame.draw.rect(screen, (240, 70, 70), r, 4, border_radius=8)
            pygame.draw.line(screen, (240, 70, 70), (r.left + 8, r.top + 8), (r.right - 8, r.bottom - 8), 4)
            pygame.draw.line(screen, (240, 70, 70), (r.left + 8, r.bottom - 8), (r.right - 8, r.top + 8), 4)
        else:
            pygame.draw.rect(screen, (255, 220, 150), r, 2, border_radius=8)
    ui_button(screen, resp, "RESPAWN", font, "green", len(sel) == need)
    ui_button(screen, menu, "MAIN MENU", font, "orange")


def drop_btn_rect(hotbar, sw, sh):
    """Nút Drop nằm ngay trên hotbar, sát mép phải."""
    img, x, y, scale = hotbar.layout(sw, sh)
    w, h = 80, 36
    return pygame.Rect(x + img.get_width() - w, y - h - 6, w, h)


async def play(screen, clock, font, small, data):
    """Vòng lặp chơi. Trả về khi người chơi chọn Main menu."""

    # Joystick ảo
    R = 70
    KR = 30
    base = pygame.Surface((R * 2 + 4, R * 2 + 4), pygame.SRCALPHA)
    pygame.draw.circle(base, (255, 255, 255, 50), (R + 2, R + 2), R)
    pygame.draw.circle(base, (255, 255, 255, 130), (R + 2, R + 2), R, 3)
    knob = pygame.Surface((KR * 2, KR * 2), pygame.SRCALPHA)
    pygame.draw.circle(knob, (255, 255, 255, 150), (KR, KR), KR)
    pygame.draw.circle(knob, (255, 255, 255, 220), (KR, KR), KR, 3)

    # Bóng dưới chân
    shadow = pygame.Surface((32, 12), pygame.SRCALPHA)
    pygame.draw.ellipse(shadow, (0, 0, 0, 70), (0, 0, 32, 12))

    hotbar = Hotbar()
    px, py = data.get("pos") or find_spawn()
    hotbar.load(data.get("hotbar"))
    hp0 = data.get("hp")
    ST = {"hp": float(HP_MAX) if hp0 is None else max(0.0, min(float(hp0), float(HP_MAX))),
          "invuln": 0.0, "flash": 0.0, "since_hit": 99.0, "spawn_t": 5.0}
    ST["dead"] = ST["hp"] <= 0
    h0 = data.get("hunger")
    ST["hunger"] = float(HUNGER_MAX) if h0 is None else max(0.0, min(float(h0), float(HUNGER_MAX)))
    ST["starve_t"] = 0.0
    slimes = []
    death_sel = set()
    action, facing, flip = "idle", "down", False
    anim_t = 0.0
    stick_active = False
    stick = (0.0, 0.0)
    cache = {}
    chunk_px = CHUNK * TILE
    press = None            # chạm vào thế giới: {"tile", "held", "done"}
    craft_open = False
    craft_page = 0
    menu_open = False
    toast = ["", 0.0]

    def say(msg):
        toast[0], toast[1] = msg, 1.8

    def hit_slime(wp):
        """Chạm trúng quái thì đánh nó (trả True để không đặt khối)."""
        best, bd = None, SLIME_TAP_R
        for s in slimes:
            d = math.hypot(wp[0] - s["x"], wp[1] - (s["y"] - 12))
            if d <= bd:
                best, bd = s, d
        if best is None:
            return False
        if math.hypot(best["x"] - px, best["y"] - py) > REACH:
            say("Too far - move closer")
            return True
        best["hp"] -= tool_attack(hotbar)
        best["flash"] = 0.18
        d = max(1.0, math.hypot(best["x"] - px, best["y"] - py))
        best["kx"], best["ky"] = (best["x"] - px) / d * SLIME_KNOCK, (best["y"] - py) / d * SLIME_KNOCK
        if best["hp"] <= 0:
            slimes.remove(best)
        return True

    def hit_pillar(wp):
        """Chạm vào trụ hắc thì đánh nó (dụng cụ cầm trên tay quyết định sát thương)."""
        for z in zones_near(px, py, 600):
            ccx, base = (z[0] + 0.5) * TILE, (z[1] + 1) * TILE - 4
            if abs(wp[0] - ccx) <= 34 and base - 128 <= wp[1] <= base + 6:
                if not reach_ok(z[0], z[1]):
                    say("Too far - move closer")
                    return True
                held = held_tool(hotbar)
                dmg = TOOL_DEF[held]["pillar"] if held else 1
                key = (z[0], z[1])
                hp = PILLAR_HURT.get(key, PILLAR_HP) - dmg
                PILLAR_FLASH[key] = 0.18
                if hp <= 0:
                    DEAD_PILLARS.add(key)
                    PILLAR_HURT.pop(key, None)
                    say("Dark pillar destroyed!")
                    cache.clear()                 # vẽ lại nền để vùng tối biến mất
                else:
                    PILLAR_HURT[key] = hp
                return True
        return False

    def reach_ok(gx, gy):
        return math.hypot((gx + 0.5) * TILE - px, (gy + 0.5) * TILE - (py - 12)) <= REACH

    def do_craft(rec):
        out = rec["output"]
        if out in TOOL_DEF and out in hotbar.tools:
            say(f"Already have {ITEM_NAME.get(out, out)}")
            return
        for item, n in rec["inputs"]:
            if hotbar.count(item) < n:
                say(f"Need {n} {ITEM_NAME.get(item, item)}")
                return
        for item, n in rec["inputs"]:
            hotbar.remove(item, n)
        if not hotbar.add(rec["output"], rec["count"]):
            for item, n in rec["inputs"]:
                hotbar.add(item, n)
            say("Hotbar full")
            return
        say(f"Crafted {rec['count']} {ITEM_NAME.get(rec['output'], rec['output'])}")

    def do_drop():
        """Vứt 1 cái của ô đang chọn (rìu/cúp thì vứt luôn, mất tác dụng)."""
        sel = hotbar.items[hotbar.selected]
        if sel is None:
            say("Nothing to drop")
            return
        hotbar.remove(sel, 1)
        say(f"Dropped {ITEM_NAME.get(sel, sel)}")

    def remove_object(gx, gy):
        if (gx, gy) in CROPS:
            del CROPS[(gx, gy)]
        elif (gx, gy) in BLOCKS:
            del BLOCKS[(gx, gy)]
        else:
            REMOVED.add((gx, gy))
            cache.pop((gx // CHUNK, gy // CHUNK), None)   # vẽ lại chunk không còn vật đó

    def eat(item):
        """Cầm nông sản chạm vào màn hình = ăn: hồi đói và máu."""
        hg, hl = FOOD[item]
        if ST["hunger"] >= HUNGER_MAX - 0.01 and ST["hp"] >= HP_MAX - 0.01:
            say("Not hungry")
            return
        hotbar.remove(item)
        ST["hunger"] = min(float(HUNGER_MAX), ST["hunger"] + hg)
        ST["hp"] = min(float(HP_MAX), ST["hp"] + hl)
        ST["starve_t"] = 0.0
        say("Ate %s  +%g food  +%g HP" % (ITEM_NAME.get(item, item), hg, hl))

    def till(gx, gy):
        """Cầm cuốc chạm vào ô cỏ = cày đất (có thể nhặt được hạt giống)."""
        if not reach_ok(gx, gy):
            say("Too far - move closer")
            return
        if (gx, gy) in TILLED:
            say("Already tilled")
            return
        if (terrain(gx, gy) != GRASS or (gx, gy) in BLOCKS or tile_object(gx, gy) is not None
                or is_pillar(gx, gy)):
            say("Can't till here")
            return
        TILLED.add((gx, gy))
        cache.pop((gx // CHUNK, gy // CHUNK), None)      # vẽ lại nền chunk có đất mới
        if random.random() < SEED_CHANCE:
            seed = random.choice(list(SEED_OF))
            if hotbar.add(seed):
                say("Found " + ITEM_NAME.get(seed, seed))

    def plant(gx, gy, seed):
        """Cầm hạt giống chạm vào ô đất đã cày = gieo."""
        if not reach_ok(gx, gy):
            say("Too far - move closer")
            return
        if (gx, gy) not in TILLED:
            say("Till the soil first (hold a Hoe)")
            return
        if (gx, gy) in CROPS:
            say("Already planted")
            return
        if (gx, gy) in BLOCKS:
            say("Can't plant here")
            return
        CROPS[(gx, gy)] = {"type": SEED_OF[seed], "age": 0.0}
        hotbar.remove(seed)

    def try_place(gx, gy):
        sel = hotbar.items[hotbar.selected]
        if sel in FOOD:
            eat(sel)
            return
        if sel in TOOL_DEF and TOOL_DEF[sel]["type"] == "hoe":
            till(gx, gy)
            return
        if sel in SEED_OF:
            plant(gx, gy, sel)
            return
        if sel not in BLOCK_DIG:
            return
        if not reach_ok(gx, gy):
            say("Too far - move closer")
            return
        body = pygame.Rect(int(px - HALF_W), int(py - BOX_H), 2 * HALF_W, BOX_H)
        if (terrain(gx, gy) == WATER or tile_object(gx, gy) is not None or is_pillar(gx, gy)
                or pygame.Rect(gx * TILE, gy * TILE, TILE, TILE).colliderect(body)):
            say("Can't place here")
            return
        BLOCKS[(gx, gy)] = sel
        hotbar.remove(sel)

    while True:
        dt = min(clock.tick(60) / 1000.0, 0.05)
        await asyncio.sleep(0)
        sw, sh = screen.get_size()
        jc = (int(sw * SAFE_X) + R + 30, hotbar.top(sw, sh) - R - 25)   # tâm joystick, phía trên hotbar
        ix = int(round(px - sw / 2))
        iy = int(round(py - 24 - sh / 2))

        for event in pygame.event.get():
            if event.type == pygame.QUIT:
                save_game(px, py, hotbar, ST["hp"])      # tự lưu khi tắt game
                pygame.quit()
                sys.exit()
            elif ST["dead"]:
                if event.type == pygame.MOUSEBUTTONDOWN and event.button == 1:
                    entries = death_entries(hotbar)
                    need = min(DEATH_COST, len(entries))
                    dpanel, dcells, dresp, dmenu = death_layout(sw, sh, len(entries))
                    mx, my = event.pos
                    for key, r in zip(entries, dcells):
                        if r.collidepoint(mx, my):
                            if key in death_sel:
                                death_sel.discard(key)
                            elif len(death_sel) < need:
                                death_sel.add(key)
                    if dresp.collidepoint(mx, my) and len(death_sel) == need:
                        for kind, name in death_sel:
                            if kind == "t":
                                hotbar.tools.discard(name)
                            else:
                                hotbar.remove(name, hotbar.count(name))
                        death_sel.clear()
                        ST.update(hp=float(HP_MAX), hunger=float(HUNGER_MAX), starve_t=0.0, dead=False, invuln=3.0, flash=0.0, since_hit=99.0, spawn_t=8.0)
                        px, py = find_spawn()
                        slimes.clear()
                        say("Respawned")
                        save_game(px, py, hotbar, ST["hp"])
                    elif dmenu.collidepoint(mx, my):
                        save_game(px, py, hotbar, ST["hp"])
                        return
            elif event.type == pygame.MOUSEBUTTONDOWN and event.button == 1:
                mx, my = event.pos
                cpanel, crows, cprev, cnext, cclose = craft_layout(sw, sh)
                cpages = craft_pages(len(crows))
                if menu_open:
                    mp, resume, save_b, quit_b = pause_rects(sw, sh)
                    if save_b.collidepoint(mx, my):
                        say("Saved" if save_game(px, py, hotbar, ST["hp"]) else "Save failed")
                    elif quit_b.collidepoint(mx, my):
                        save_game(px, py, hotbar, ST["hp"])
                        return
                    elif resume.collidepoint(mx, my) or not mp.collidepoint(mx, my):
                        menu_open = False
                elif craft_open:
                    hit = False
                    for i, rr in enumerate(crows):
                        idx = min(craft_page, cpages - 1) * len(crows) + i
                        if idx < len(RECIPES) and row_button(rr).collidepoint(mx, my):
                            do_craft(RECIPES[idx])
                            hit = True
                    if hit:
                        pass
                    elif cprev.collidepoint(mx, my):
                        craft_page = max(0, craft_page - 1)
                    elif cnext.collidepoint(mx, my):
                        craft_page = min(cpages - 1, craft_page + 1)
                    elif cclose.collidepoint(mx, my) or not cpanel.collidepoint(mx, my):
                        craft_open = False
                elif craft_btn_rect(sw, sh).collidepoint(mx, my):
                    craft_open = True
                elif menu_btn_rect(sw, sh).collidepoint(mx, my):
                    menu_open = True
                elif drop_btn_rect(hotbar, sw, sh).collidepoint(mx, my):
                    do_drop()
                else:
                    slot = hotbar.slot_at(mx, my, sw, sh)
                    if slot is not None:
                        hotbar.selected = slot
                    elif hotbar.covers(mx, my, sw, sh):
                        pass
                    elif (mx - jc[0]) ** 2 + (my - jc[1]) ** 2 <= (R * 1.3) ** 2:
                        stick_active = True
                    else:
                        press = {"tile": (int(math.floor((mx + ix) / TILE)), int(math.floor((my + iy) / TILE))),
                                 "held": 0.0, "done": False,
                                 "wpos": (mx + ix, my + iy)}
            elif event.type == pygame.MOUSEBUTTONUP and event.button == 1:
                if press is not None and not press["done"] and press["held"] < HOLD_TAP:
                    if not hit_slime(press["wpos"]) and not hit_pillar(press["wpos"]):      # chạm quái / trụ = đánh
                        try_place(*press["tile"])       # chạm nhanh = đặt khối
                press = None
            elif event.type == pygame.MOUSEWHEEL and craft_open:
                crows_n = len(craft_layout(sw, sh)[1])
                craft_page = min(max(0, craft_page - event.y), craft_pages(crows_n) - 1)
            elif event.type == pygame.KEYDOWN:
                if pygame.K_1 <= event.key <= pygame.K_8:
                    hotbar.selected = event.key - pygame.K_1
                elif event.key == pygame.K_c:
                    craft_open = not craft_open
                elif event.key == pygame.K_q and not craft_open and not menu_open:
                    do_drop()
                elif event.key == pygame.K_ESCAPE:
                    menu_open = not menu_open

        if ST["dead"]:
            press = None
            stick_active = False
        pressed = pygame.mouse.get_pressed()[0]
        if not pressed:
            press = None

        # --- Joystick (chuột hoặc cảm ứng) ---
        if pressed and stick_active:
            mx, my = pygame.mouse.get_pos()
            vx, vy = mx - jc[0], my - jc[1]
            dist = math.hypot(vx, vy)
            if dist > R:
                vx, vy = vx / dist * R, vy / dist * R
            stick = (vx, vy)
        elif not pressed:
            stick_active = False
            stick = (0.0, 0.0)

        # --- Giữ để đào ---
        dig_ratio, dig_tile = 0.0, None
        if press is not None and not press["done"] and not craft_open and not menu_open:
            press["held"] += dt
            if press["held"] >= HOLD_TAP:
                gx, gy = press["tile"]
                obj = tile_object(gx, gy)
                if obj is not None:
                    if not reach_ok(gx, gy):
                        say("Too far - move closer")
                        press["done"] = True
                    else:
                        item, secs = dig_info(obj)
                        secs /= tool_speed(hotbar, item)
                        dig_tile, dig_ratio = (gx, gy), min(press["held"] / secs, 1.0)
                        if press["held"] >= secs:
                            if hotbar.add(item):
                                if obj[0] == "crop" and crop_mature(CROPS[obj[1]]):
                                    hotbar.add(item)                  # thu hoạch được 2 nông sản
                                    if random.random() < 0.5:
                                        hotbar.add(CROP_DEF[CROPS[obj[1]]["type"]]["seed"])
                                    say("Harvested " + ITEM_NAME.get(item, item))
                                remove_object(gx, gy)
                            else:
                                say("Hotbar full")
                            press["done"] = True
                            dig_tile = None

        dx, dy = stick[0] / R, stick[1] / R

        # --- Bàn phím ---
        keys = pygame.key.get_pressed()
        kx = (keys[pygame.K_d] or keys[pygame.K_RIGHT]) - (keys[pygame.K_a] or keys[pygame.K_LEFT])
        ky = (keys[pygame.K_s] or keys[pygame.K_DOWN]) - (keys[pygame.K_w] or keys[pygame.K_UP])
        if (kx or ky) and not ST["dead"]:
            dx, dy = float(kx), float(ky)

        mag = math.hypot(dx, dy)
        if mag > 1:
            dx, dy, mag = dx / mag, dy / mag, 1.0
        moving = mag > 0.2

        prev_action = action
        if moving:
            vx, vy = dx * PLAYER_SPEED * dt, dy * PLAYER_SPEED * dt
            if not blocked(px + vx, py):
                px += vx
            if not blocked(px, py + vy):
                py += vy
            if abs(dx) > abs(dy):
                facing, flip = "side", dx < 0
            else:
                facing, flip = ("down" if dy > 0 else "up"), False
            action = "run"
        else:
            action = "idle"

        if action != prev_action:
            anim_t = 0.0
        anim_t += dt
        frames = ANIM[(action, facing, flip)]
        period = 0.11 if action == "run" else 0.45
        frame = frames[int(anim_t / period) % len(frames)]

        # --- Quái, sát thương, hồi máu ---
        ST["flash"] = max(0.0, ST["flash"] - dt)
        if not (ST["dead"] or menu_open or craft_open):
            ST["invuln"] = max(0.0, ST["invuln"] - dt)
            ST["since_hit"] += dt
            ST["hunger"] = max(0.0, ST["hunger"] - HUNGER_DRAIN * dt)
            if ST["hunger"] <= 0:
                ST["starve_t"] += dt
                if ST["starve_t"] >= STARVE_EVERY:
                    ST["starve_t"] = 0.0
                    if ST["hp"] > 1:
                        ST["hp"] = max(1.0, ST["hp"] - 1)
                        ST["flash"] = 0.3
                        ST["since_hit"] = 0.0
                        say("Starving! Eat something")
            else:
                ST["starve_t"] = 0.0
            if ST["hunger"] > 0 and ST["since_hit"] > REGEN_DELAY and ST["hp"] < HP_MAX:
                ST["hp"] = min(float(HP_MAX), ST["hp"] + REGEN_RATE * dt)
            lost = update_slimes(slimes, ST, px, py, dt)
            if lost:
                ST["hp"] -= lost
                ST["flash"] = 0.3
                ST["since_hit"] = 0.0
                if ST["hp"] <= 0:
                    ST["hp"] = 0.0
                    ST["dead"] = True
                    death_sel.clear()
                    save_game(px, py, hotbar, ST["hp"])    # lưu luôn để không thoát game lách chết

        # --- Camera đi theo nhân vật ---
        ix = int(round(px - sw / 2))
        iy = int(round(py - 24 - sh / 2))

        c0x, c0y = ix // chunk_px, iy // chunk_px
        c1x, c1y = (ix + sw) // chunk_px, (iy + sh) // chunk_px

        if len(cache) > 60:
            cache.clear()

        for cy in range(c0y, c1y + 1):
            for cx in range(c0x, c1x + 1):
                if (cx, cy) not in cache:
                    cache[(cx, cy)] = build_chunk(cx, cy)
                screen.blit(cache[(cx, cy)], (cx * chunk_px - ix, cy * chunk_px - iy))

        # --- Cây trồng: lớn dần theo thời gian, vẽ trên nền đất ---
        if not menu_open:
            for c in CROPS.values():
                c["age"] += dt
        for (gx, gy), c in CROPS.items():
            if -TILE < gx * TILE - ix < sw and -TILE < gy * TILE - iy < sh:
                screen.blit(SPR["crop_%s_%d" % (c["type"], crop_stage(c))], (gx * TILE - ix, gy * TILE - iy))

        # --- Vùng hắc ám (nền tối) ---
        zs = zones_in_rect(ix, iy, ix + sw, iy + sh)
        for k in list(PILLAR_FLASH):
            PILLAR_FLASH[k] -= dt
            if PILLAR_FLASH[k] <= 0:
                del PILLAR_FLASH[k]

        # --- Khối đã đặt: khối phía sau nhân vật vẽ trước, phía trước vẽ sau ---
        vis = [(g, SPR[BLOCK_SPR.get(BLOCKS[g], "b_wood")]) for g in BLOCKS
               if -TILE < g[0] * TILE - ix < sw and -TILE < g[1] * TILE - iy < sh]
        for (gx, gy), img in vis:
            if (gy + 1) * TILE <= py:
                screen.blit(img, (gx * TILE - ix, gy * TILE - iy))
        for z in zs:
            if (z[1] + 1) * TILE <= py:
                draw_pillar(screen, z, ix, iy)

        # --- Vẽ quái (phía sau nhân vật) và nhân vật ---
        order = sorted(slimes, key=lambda m: m["y"])
        for m in order:
            if m["y"] <= py and -60 < m["x"] - ix < sw + 60 and -60 < m["y"] - iy < sh + 60:
                draw_slime(screen, m, ix, iy)
        sx, sy = int(px - ix), int(py - iy)
        if ST["invuln"] <= 0 or int(ST["invuln"] * 10) % 2 == 0:
            screen.blit(shadow, (sx - 16, sy - 8))
            fw, fh = frame.get_size()
            screen.blit(frame, (sx - fw // 2, sy - fh + 2))
            held = held_tool(hotbar)
            if held:                              # dụng cụ đang cầm hiện bên cạnh nhân vật
                hic = item_icon(held, 30)
                left = facing == "side" and flip
                if left:
                    hic = pygame.transform.flip(hic, True, False)
                bob = 3 if action == "run" and int(anim_t / 0.11) % 2 else 0
                hx = sx + (-16 if left else 16)
                hy = sy - int(fh * 0.4) + bob
                screen.blit(hic, (hx - hic.get_width() // 2, hy - hic.get_height() // 2))
        for m in order:
            if m["y"] > py and -60 < m["x"] - ix < sw + 60 and -60 < m["y"] - iy < sh + 60:
                draw_slime(screen, m, ix, iy)

        for (gx, gy), img in vis:
            if (gy + 1) * TILE > py:
                screen.blit(img, (gx * TILE - ix, gy * TILE - iy))
        for z in zs:
            if (z[1] + 1) * TILE > py:
                draw_pillar(screen, z, ix, iy)

        # --- Thanh tiến độ đào ---
        if dig_tile is not None:
            bx, by = dig_tile[0] * TILE - ix, dig_tile[1] * TILE - iy
            pygame.draw.rect(screen, (255, 255, 255), (bx, by, TILE, TILE), 2)
            pygame.draw.rect(screen, (0, 0, 0), (bx, by - 14, TILE, 9))
            pygame.draw.rect(screen, (255, 200, 40), (bx + 1, by - 13, int((TILE - 2) * dig_ratio), 7))

        # --- Joystick ---
        screen.blit(base, (jc[0] - R - 2, jc[1] - R - 2))
        screen.blit(knob, (jc[0] + stick[0] - KR, jc[1] + stick[1] - KR))

        hotbar.draw(screen)
        ui_button(screen, drop_btn_rect(hotbar, sw, sh), "Drop", small, "orange",
                  hotbar.items[hotbar.selected] is not None)
        HUNGER_NOW[0] = ST["hunger"]
        draw_hp(screen, small, ST["hp"], dt)
        draw_hunger(screen, small, ST["hunger"])

        label = font.render(f"Tile: {int(px // TILE)}, {int(py // TILE)}", True, (255, 255, 255))
        lx, ly = int(sw * SAFE_X) + 6, int(sh * SAFE_Y) + 6
        pygame.draw.rect(screen, (0, 0, 0), (lx, ly, label.get_width() + 12, label.get_height() + 8))
        screen.blit(label, (lx + 6, ly + 4))

        draw_craft_button(screen, small)
        ui_button(screen, menu_btn_rect(sw, sh), "Menu", small, "blue")
        if craft_open:
            draw_craft_panel(screen, hotbar, font, small, craft_page)
        if menu_open:
            draw_pause(screen, font)

        if ST["flash"] > 0 and not ST["dead"]:
            fl = pygame.Surface((sw, sh), pygame.SRCALPHA)
            fl.fill((255, 0, 0, int(110 * ST["flash"] / 0.3)))
            screen.blit(fl, (0, 0))
        if ST["dead"]:
            draw_death(screen, font, small, hotbar, death_sel)

        if toast[1] > 0:
            toast[1] -= dt
            t = font.render(toast[0], True, (255, 255, 255))
            tr = pygame.Rect(0, 0, t.get_width() + 20, t.get_height() + 12)
            tr.midtop = (sw // 2, int(sh * SAFE_Y) + 104)
            pygame.draw.rect(screen, (0, 0, 0), tr, border_radius=8)
            screen.blit(t, (tr.x + 10, tr.y + 6))

        pygame.display.flip()

# ---------- Nhạc nền ----------
MUSIC_EXT = (".ogg", ".mp3", ".wav", ".flac")
MUSIC_VOLUME = 0.5          # 0.0 - 1.0
GAP_MS = 8000               # nghỉ giữa các bài (ms)


class Music:
    """Phát ngẫu nhiên các bài trong thư mục music/ (cạnh file game). Nhấn M để bật/tắt."""

    def __init__(self):
        self.ok = False
        self.tracks = []
        self.queue = []
        self.muted = False
        self.next_at = 0
        self.m_was_down = False
        self.started = False
        try:
            pygame.mixer.init()
            base = os.path.dirname(os.path.abspath(__file__))
            for folder in (os.path.join(base, "music"), base):
                if os.path.isdir(folder):
                    self.tracks += [os.path.join(folder, f) for f in sorted(os.listdir(folder))
                                    if f.lower().endswith(MUSIC_EXT)]
            self.ok = bool(self.tracks)
            pygame.mixer.music.set_volume(MUSIC_VOLUME)
        except Exception as e:
            print("Không bật được nhạc:", e)

    def _play_next(self):
        if not self.queue:
            self.queue = self.tracks[:]
            random.shuffle(self.queue)
        while self.queue:
            path = self.queue.pop()
            try:
                pygame.mixer.music.load(path)
                pygame.mixer.music.play(fade_ms=2500)
                return
            except Exception as e:
                print("Không phát được", path, e)
                if path in self.tracks:
                    self.tracks.remove(path)
        self.ok = False

    def update(self):
        if not self.ok:
            return
        keys = pygame.key.get_pressed()
        down = keys[pygame.K_m]
        if down and not self.m_was_down:
            self.muted = not self.muted
            pygame.mixer.music.set_volume(0 if self.muted else MUSIC_VOLUME)
        self.m_was_down = down
        now = pygame.time.get_ticks()
        if not pygame.mixer.music.get_busy():
            if self.next_at == 0:
                self.next_at = now + (GAP_MS if self.started else 0)
            if now >= self.next_at:
                self.next_at = 0
                self.started = True
                self._play_next()


class MusicClock:
    """Bọc pygame Clock: mỗi frame tự cập nhật nhạc."""

    def __init__(self, clock, music):
        self._c = clock
        self._m = music

    def tick(self, *a):
        self._m.update()
        return self._c.tick(*a)

    def __getattr__(self, name):
        return getattr(self._c, name)


async def main():
    pygame.init()
    screen = pygame.display.set_mode((800, 480), pygame.RESIZABLE)
    pygame.display.set_caption("Infinite Tilemap")
    load_sprites()
    clock = MusicClock(pygame.time.Clock(), Music())
    font = pygame.font.Font(None, 26)
    small = pygame.font.Font(None, 22)
    title_font = pygame.font.Font(None, 52)

    while True:
        kind, seed = await run_menu(screen, clock, title_font, font, small)
        if kind == "new":
            set_seed(seed)
            BLOCKS.clear()
            REMOVED.clear()
            DEAD_PILLARS.clear()
            PILLAR_HURT.clear()
            TILLED.clear()
            CROPS.clear()
            data = {}
        else:
            data = load_game()
            if data is None:       # file lưu hỏng -> quay lại menu
                continue
        await play(screen, clock, font, small, data)


# ---------- Sprite cắt từ ảnh palette, mã hóa base64 ----------
SPRITES = {
    "farm_cells": (
        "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"
    ),
    "farm_icons": (
        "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"
    ),
    "flower_b0": (
        "iVBORw0KGgoAAAANSUhEUgAAAAYAAAAGCAYAAADgzO9IAAAAoUlEQVR42gGWAGn/AAEBAQBGVUYSnrCr3ZGgn90O"
        "HBwSAAEBAAF4h4cRDA4RsxwgGzv7+P0A4dvhxfz/BU0CIhsoxC8vMzvW1dz+6Ofs/Dw9QzsMBQTEA0ZOVNb7/vo9"
        "BgYGDwICAwTt7vDr/Pj+YAAAAAAAY3R0e7LJyP+esrToSFtbNQAAAAADf39/BO7u7uEDBwI8CAYEYI58fsmqqqoD"
        "PC89BdlyHSAAAAAASUVORK5CYII="
    ),
    "flower_b1": (
        "iVBORw0KGgoAAAANSUhEUgAAAAYAAAAHCAYAAAArkDztAAAAuklEQVR42gGvAFD/Af///wJcSVwMKz8yvRIRD2lo"
        "aGTMqqqqAwIBAQEGGy4grioqKjMTFhawXmRqK1ZWVv0Bh4qPzRoaGjLj4+L7DAwOBQ0MDOIEAvxIAggICC0JCgoA"
        "9fX2Bejn5vsXFxYe5+jstAMVGyGk/v/9RSUmJREPDg8F0NDR4uPi40oD0s7K8CEkJg4sLi5GAQD/5crGyEmjo53W"
        "A2ZmZgX9+QDf+/77O/v1/F6NjYXRqqqqAztoSfy1Up+kAAAAAElFTkSuQmCC"
    ),
    "flower_b2": (
        "iVBORw0KGgoAAAANSUhEUgAAAAYAAAAHCAYAAAArkDztAAAAuklEQVR42gGvAFD/ANTU1AYAAAAAkJOYn4uJk58A"
        "AAAAqtSqBgAAAAAAgZOMmLO8wv+op7f/bWh8mAAAAAABn7aswgEAAz3w6fD9BAADABAKDwPm5+PDAgsLDjYDAgMA"
        "7fDqA/b78wMPGQsADxMMNgMVCiKQBQ8BPR0bGxsGBAX+2dfaxcnS1S8ClpaB9Obf4XQMDQ0E//8ABNDMy3Srlpb0"
        "AWaZmQUF398OEBENjP38+wDY2N10Fjw88tGZRoA0zr/PAAAAAElFTkSuQmCC"
    ),
    "flower_b3": (
        "iVBORw0KGgoAAAANSUhEUgAAAAYAAAAHCAYAAAArkDztAAAAuklEQVR42gGvAFD/AH9/fwIRMzMPfYyV3J+tudxV"
        "ZncP////AgMAACAHPz84shwgIjMTFhUSBQT+Nl5VcakBdn+F0DM6Oy/d4eP98/TzATIuLgLw6efRAgoQDYnu8O/4"
        "AwMCAwwLC//19vTvAgQAiQAAAAAAU2ZsUpittOizydD+eIuPdwAAAAACf39/Bq2alK7h4NzZ7e3pAePi3wz///8B"
        "A8HBwf5VVVUD+gYF2uvm5C3r7u10BPr69vDoUarFvNm7AAAAAElFTkSuQmCC"
    ),
    "flower_b4": (
        "iVBORw0KGgoAAAANSUhEUgAAAAYAAAAGCAYAAADgzO9IAAAAoUlEQVR42gGWAGn/AQEBAQBUVGISS0lFy/b28wCi"
        "pJ01ycnJ7gNtbX8OKicjthMTEy4AAQERFRQYPBoaJa8EKCYj0xgYFx7Q0M7/AQEA/T0/OjsuLizEBOnq6AACAwIA"
        "Dw4P/QMEAgTo5+nrDxAMagPT1M2eGiEgPi4zLx8LDQnqu768THd1ccYC7+/v8uz07k3m6+PP6/XsUaCbl8uqqqoD"
        "Fx88SJ5OEI0AAAAASUVORK5CYII="
    ),
    "flower_b5": (
        "iVBORw0KGgoAAAANSUhEUgAAAAYAAAAGCAYAAADgzO9IAAAAoUlEQVR42gGWAGn/AQEBAQBFVFQSWlFWy+jq6QCw"
        "qLI1yci67gNpaXgRLCgusxIfHi/+CgkRDBEOPCEoJa8DYGBjzSUnJzPP2NX+AgQD/SwsLSD89vxNAv8DAGvv8e/d"
        "FhQU/gwMCwTw6+vrCAwHagAAAAAAZ292e7DCx/+Uq67oW2lzNQAAAAADf39/BOzw9eEICwc8+fP0YI6AeclVqqoD"
        "qUg8b36UdZMAAAAASUVORK5CYII="
    ),
    "flower_y0": (
        "iVBORw0KGgoAAAANSUhEUgAAAAcAAAAICAYAAAA1BOUGAAAA80lEQVR42gHoABf/AY2GY24PEwlEZmmZTqioUAPk"
        "3/1sCQ0XkODn81QCDhX7kU1QHE2bmzKTVlarBiYq7pA7PyP/EREMrAT8/eEA8vcC/R4h+2ygoxMkExnn+wMH6AT8"
        "/vqCBP/9//0GAgQDKScl+iUkDEgIBwP67PH4ASMiFKgC+PT/Ns3G5O/48QgGEwol+ebf+gbHwtDv09HPBwAAAAAA"
        "ZVceOruwWdzx5332opUx3E9GADoAAAAAAp9/XwibqeLGxtn5z7/U8AnN5hDPsboBxl9/HwgBAAAAAVVVAAIRH0gg"
        "BhISruvu4FL+4cbgq6sA/uTMaNep2JmlAAAAAElFTkSuQmCC"
    ),
    "flower_y1": (
        "iVBORw0KGgoAAAANSUhEUgAAAAcAAAAHCAYAAADEUlfTAAAA1klEQVR42gHLADT/AYaATF0ZGf6i2tnYd4eO3oqI"
        "hjyMDQ8OFOrq5XADWVYq0TY6GQDz8eRFJSPyEzMzIXAzOCYwBgwOoAQFBe4AFRUL/jc4GgAnJgltIyoZ+/sA8wXN"
        "ysWgBOjo7+7n6QgSERgO/RkgG/r8/v4G2NLd+AED/o4DFhkCqezy8k0JEQgTChEQ/s7Q4OfAwd1aiIHlsgAAAQEA"
        "OkgAI5urPtm/0ln/eYUxrgAAAAB/nx8IAlWpVAPGuADd9vgTQ8zK99P5+gR4VVUAA4Bh4fm0FFeN1Yw1gAAAAABJ"
        "RU5ErkJggg=="
    ),
    "flower_y2": (
        "iVBORw0KGgoAAAANSUhEUgAAAAYAAAAHCAYAAAArkDztAAAAuklEQVR42gGvAFD/AZqQVXoEA/wvYm2xVwAAAACo"
        "pV2p/QIF0QQmJQ6FDhXwAHp6/uIPExIAMjkDVv78GVYEBAbzABUZ/vxESiB0CQkJABEU+/z39P0EBOHk6+8UIQUR"
        "ICIg+v8DAP/n6+YH5N377wMjJvuu+//8QxIVFhTx9PwGvr3Y5MO7zjwDxsbz7hofHQ4bHh5G5+n75b++00ijnfvZ"
        "A2ZmZgUB/fHf+v8UO/v8EV6LfsvRqqoAA94RUR33ZYptAAAAAElFTkSuQmCC"
    ),
    "flower_y3": (
        "iVBORw0KGgoAAAANSUhEUgAAAAYAAAAHCAYAAAArkDztAAAAuklEQVR42gGvAFD/AHt/Nnp3fiWpamoVDAAAAgCw"
        "q2E3AAAAAAGsq1f/DhPhAIyOyCk3MSJUVVNSg9fX9pMEHhsMABYcGvxZVhOeDA0HORYbAfrg4/RtBPDv9O8gJBAR"
        "QkQwOfz/B/z9//UG5+jl6gLW1OA319bt1QwMGvn69wAAzcvc1ff8ATwAAAAAAH19MnrX12D/u7lH/2ReIXoAAAAA"
        "A5mZZgXj4+ffBAgTTunqAe/o4fFzZmse9umcTOscoidSAAAAAElFTkSuQmCC"
    ),
    "flower_y4": (
        "iVBORw0KGgoAAAANSUhEUgAAAAYAAAAHCAYAAAArkDztAAAAuklEQVR42gGvAFD/Aa21OHrj4+oxcGjeVaenT2AS"
        "ERyfycraYQOTmTbC+PflKi0u9hoiIh2AGhceAeLf51AE/PwDACkrJ/wcHRRmDwgY//73BAEC/QZ7AzU4GG/+AwQL"
        "BQUT9/f2Bv3d2fWDYGeqhAP4++Wu+wEEQfz8BhrLzuPDZmK2Y2aZMwUCta762/D0F6P1/xIB4+X+Cv///wEAzQAA"
        "BGZmMwUC/vun4uP5VAIFC3QBAQH/AAAA/IGDUFYZfS+9AAAAAElFTkSuQmCC"
    ),
    "flower_y5": (
        "iVBORw0KGgoAAAANSUhEUgAAAAYAAAAICAYAAADaxo44AAAA00lEQVR42gHIADf/AGl2L3Z2hDumAAEDAL+/fwSG"
        "k1ATAAAAAwQhGQWJOjknABIC9d1BQYGErKxCs7i4V9UEEgn8ACQWA/3yIQZ8oJAfOjEnEDn+Aw45BPj1+/4JBAID"
        "PTcq/Pz8H0IDCQ/72ODyBQLw8vk7wMPR8/T7/gQFDBf60tfkBcbH3OEDvsHu5BQa+ssVHhxCCRMZCbe80s+mqM1E"
        "BH9/KgaBgda8FCz43esE8hzY6wyrzc0A5wEAAAABqqoAAr7aSDUBBAyQ7OnkUxH1++rplFZfJY4TmwAAAABJRU5E"
        "rkJggg=="
    ),
    "g_mound": (
        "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"
    ),
    "g_stones": (
        "iVBORw0KGgoAAAANSUhEUgAAABoAAAASCAYAAABFGc6jAAAE+0lEQVR42oWUO4xcZxXHf+d73HtndnbWO2MvXsdG"
        "66RbERmILEERxEPQIB7NAkpLhzBKQIoLimVRJAcQIKVAokkQHUwBQgQKlC4FFJGQUKK140SxyPqx3vHs7MzcuY/v"
        "+w6FCaIx/JvTnKOjc/7ndwRUdnd/YG/cuHux2xu+Njx79jxRNYbWWGNBE846BBAEI4IoenR4uNzf/8fHXnv99zd2"
        "dnbsaDSK/A+5K1deyvb29upnnvnWDz/x9OcubG493nprfYyRIsuxxhBCIIWI9w4rhtAGvbF/vaiQ1z/f918YjUZ/"
        "39n5rR2NvvbIZgLw/as/+fSHLz7xyoXtjz823DzvnLOSQsI7g8jDJE0g8u8qhbt37sXrb75h3nnrb/fuHbz3lcDy"
        "DYBHTWaeu/rTJy9sPf7HSx99amttbd0hIm2IiBUiSqtKUKVqI1WI1G2ibiNrg4F98tKl+vLly2c3z527OBqN4vb2"
        "tjxydW2z7OD8yqJpmqgnmVYlKSXyLCcvCrxzWO9xJmG9BRFCE7EWhmcGJszOplOn1mv+j9x0epTG04muHt4zag3W"
        "Z6gmvPMMh6dxvR5qWkSVpkpY51CNhDZgrFJWtVk2wezu7hrgg/gf7e3tKaAOPBgjSqJazDHOICIk75nPFFKJikFR"
        "NCkIqCpN09Asl7x/64DpYln94toLCWgedQsOBzgDRvCFQzSRUiSGxMnsmKpe0MZAiBFFiDEQQqSqlixmCzm6fcSD"
        "SfnEl3eubOfe2boNEcA5TWv9VfPKL6+9DbROMm/yImdlrcdiHmjbgD60gjZU1NqSVAkhoAaqqmI+m1HWNZlkfnDm"
        "DKv9wUsiFisWkYeshVDR7eZ87+q137x7cOs7bv1Uf9Zb7TI4PaCJFa1GrHNgDKGpURGs96CRmBIaE8dVRYyJ4caQ"
        "84PHKHyRsixXZz15lpFlnthWYqw2+2+vfb1h8SP3/sHtVz9y6SlWVnp2ONigUywQEUKKzJhThxbrPDEKSiCinFQl"
        "1lgkt9Q0FHnX2CLDmoy806VbdLCmjxDyPOuG8Xj+K4fPL7ZBCY3K6WKA2j51W3NSzghaE1OLNi08pIpIS6QhAJWU"
        "zF1G20ZWXMNq1sdEBw1YMRhSjNG4/trwOWfqoPVsLpOj+2wMNggkTqqSWVXSakCcRU0iakskggNfOFQU8YpkELVh"
        "2ZRoUqq6xuLxxpBiy9HxmGGx/o4zoZFqPmU6HeNWC5oYmIQpy7gAk2hTJMRAnRqiBppUY53EBBpDA3VN02KDCxJc"
        "wEhNSoKERKxKO54dcf1g/9duZb3bRh/9LJa05X2Ss1S2IhQREZjPSyaTB3FZlRGTJLStLqtFJkaYTsZQVtTLFt/t"
        "NZ3+IMvyDklBFIwLYjuWD13Y/JQzg46faJW0nhiO5rhODiliRYDEeHo/3L1/1y2XCyspkeWek/GDt4zwZj1+4Kcm"
        "a5dN+8WNra1uayX0nLooFo0BG6JGEzWE+V/ce4f//NmpQr9b9SVWx7UtnAdNWDHk3qXZbObu3Hr3T4vZ4s9Oo/TW"
        "ejq+c/93fx29evAB9p/5xs5nk7Gf7GwsXuhWc1VrJYWAbUJYTo79zcOb3xaAp5/95oud1d7zPqbgEW/EaJHlEuv6"
        "tuutfnV282D/Dy+/PPvvn7Kzu5utn7ujk9ubMtrbawC+9PyVZ4u1/s8XyzI4n6lXceW98Y/LsnnxX9GC0UquY77A"
        "AAAAAElFTkSuQmCC"
    ),
    "g_stump": (
        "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"
    ),
    "grass_blob": (
        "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"
    ),
    "grass_notch": (
        "iVBORw0KGgoAAAANSUhEUgAAAEAAAABACAYAAACqaXHeAAASPklEQVR42u2be4wn11XnP+fcW1W/369/3T0vz/sR"
        "D36EMQQ7E/PYmMws4MQrwiOPzuIs4ASkCUEK0kq7KyQLOi2ilZY/2AebQCyiJCis2TRrHgIn2aA4DQhhYBLiTdqy"
        "M/Fk7Ik9M/bMuHv69auqew5/VPVjxqPsdHvtNSRXuqqrX1d11Tn3PL/nXGFjQwC/4S7ekO08+Klt+2L30Gt3SG+0"
        "IvkMIiXqIBYwV2pxxAUXEAcXwEFEQEDcAXARxAGpUa9Aa0xLkASiBM+RxT7zZyXNn+2E+TPxHU/Ov/YP3rzrPpmY"
        "wDZCiG6QAcvPvQXo8fKP0F4/CeSwMeJfDAMSY4QTn+bf2qXZezNPkrtbQaLQikJrcqpmihEloBoJEleuQdspEdUM"
        "1WzNOiIKoo4EEFVUHRWnGFK27Rxl76u2ETvGzJOfY2Ji45zUDT85SbrhLgodHpmsJFCK2IDAwDIGFinJmulK7Qmz"
        "muT1yjVZO73GrMKsWrOucQM3wRO4GWaCuTCYN547M5NOf/05r5f07tH9P2Tj4xunI673gfHxcZ2enhb2928ui4v/"
        "K3Vmbyy2LnroSLRY4VIBCTNFDZSa6GWj/FcaEpGrGhdSB7URxBJGhWuNuCIUYL3y/PnZ/NT0Uz/9dx8///vw9/TH"
        "j0SYshejS9c+jhIe/OCDdujT3z0WhkbfWowOF8XmnDBUimWzOLMgA6Q2tA5gglOC+wtmc/EXTExwi5gbJu19BlhG"
        "VQY//9ySXriQnt9/+PCOvbe8Zt9f/7f//Wgrzf7SMmAcPTVxKh35/JH4qd//k4eHb7jlLb0tW/bokHkYWhIpnkfD"
        "JQI1mUVi6qGeYSqIxBdOrjYDIoJEQ4KBOiIgAoigMdNkAc37t3WGd/xY7Oz4qU2HbnvyzPEvfunI+JFwauqUvXQ2"
        "YAK74a67CqZg7JNjYX7puV5ZXyDLSrKQUHfUpXF5CCZOUkfE1+VhHXASTmoNvLUqZDgVI5t6XLd9S513bK7UJRuU"
        "s/+KcXh2eru+VDZAAH/Dz/zkD4xsH33o2QMXPzX5jk++9dC7v39RcyWLkLEIZiARXHECSY2Wmla5r3X4FdfldSLV"
        "JVneJytM5xYu9J86+dQXTt3/pXcATDNZvSReYGxsTAFqK98p/aEibOv85A33vO6+/vaFTmd0hk42I7ksEM2IdYZ4"
        "hqMkTZim9VLf7LTXuNvlE6PoBvIOFB0kK2qyTrnltvf9y5/b/5bDuwAfGxtbl1qv98u441d+dtHyxYJwTjZvmmfn"
        "Dmd0uCaEEigxgVocE8doIsBgus4X1Y34u17xpUIMBZ56VIvDnD8rnP1GImTb6Mx0j++8kH74sV3n5o9y1CYmJmxZ"
        "ctcrAXL42LGMq/jW24+9+Y/jaMhH9xS+68BQvXNfYcObS1RnUBZQh2CB4BFHMTFM0kaM81WeaVQAEuYD8k7Ntu0d"
        "du8b8s2jDEZ2Dh9+VOxvpiam6omJCbvrv76vAPzIkSNxXV5gfHxc7/+N30hM4UfuOdJ50/e9STZ9/77Nh47e/vHh"
        "PaNvZaRMeW8+DI8s6tDQnOShIT4ASo5LxDXQcKOx3poUWZcMtJYfRaT1Cq0ncDdCaKJGEERVVCXOl5rOXVrcXu/r"
        "/vHB27/7XT3rfGbvoRsf+YsHHnz02LFj2fHjx+3qDBgfh6NHYWpKGB/XqYkJO/ren/j5WHdPf/EzD88eP3hc9vev"
        "f/fm/Zv/XTbkA+kv5PnQJXrdeTr5JaIsgNeoK+4RPGAIjmFSA47a+hnQSK+umU0mlVIN4oiCu+KWcJxFgs5UpQ8o"
        "f6EYyn+k382jqN+95eCeR/70Y5NfYRxl6oWiGJiaEqamYGws8KEP2Rv//d2To9s3/fLQznh05NW928/83pk/2X3H"
        "ngPdbfq27jDe2zQfhnrzdItFYlhAKREz8IiT0wTv0mZw1mSFrhsxN+ChFVJtH3dSKtfEBY1tkSDUMVBHJCtSPTwc"
        "6fcLOt1QFVl4587v2nPy5/o/+8j2o9uz6anpdJm+3/beOwHiF3/rs/Vt773zfx64ae87urksZTF1vvH013jq9Ne+"
        "tHn7ps17rt+/f3hL5sOjlyRkswQtEV0EG0BysIh4Dh5wcVwSSOOVzOMGGaCNp3YBqUEqqnqBEKRJmuiCd0kpZyEV"
        "zC8FBksJrXMy7xLqbkWdhdPTZ/7wof/y0NsBDo0dyvfv3C9PnnlyAGjY9vrd77FQfyC7ccv/yYf13nxEOnnf4siW"
        "zEzmUzacdm/fNzq6ZWef/kiSXJ8lk3nESzBrxJDYSIAo3gY9Ik7wRu3ctd2y9drA0EpBgxsgjog1dkWlfU9rZ7Si"
        "yAf08ppeDnmuFHkIQaU6c/Hszbon+N47Xj27ZdOOR0d27rrXRaU7PDoVsxH7bYBOmd6YjRidUSfvV2hXGdkeAr3c"
        "RjYFyXpLMkgz5DIDtogRMRQnQzSSBMS8+U6aNa6tqG4wUV1RHWkjQiHPc9xrzKyNDGtw6AQHKkwiRMMMrHJKinxo"
        "M3R3xg/0R8MHRjf10S6Mdvu/BnTi/n1LCdByk6Z8eCns2DkvsUgIJb1YUnQrDXEWsVnElvAoGAWwbNgU3BB0JeNr"
        "gj8hibKyTRtxg1KvYh3uII6lRuLcvZUSB0kkWxs2V6CLSGZkUrFjDxTDHSuKJRsZuRhjNk9dlQbcG7eMzgYA7xVR"
        "snl6RYXkTm1LKIksF8QaqEoygAxvFuDNjrs7cgUoY8JGt75l2nIMbZeFbGZ+lfDFSE4rce2GSI0ERb2i21sk69Qa"
        "w5z2hmo0CJZcgSrmnSZOkBjwGBE13CuEJoBpiGtE0V02tpn/T4d8E4mhZZi217rJIIPTySIaAK8bm9TYpyx2OqHN"
        "inJqEqpG7alFL9e+9P875deoNi3hSHNVIcshz3NEIKUS1FbwmSjauMUYjJTSqmG5jHBZjcuFDYa2LwPxy1MMqFoX"
        "ChpAQ/s3M9xWzVI0HzQoZwqYD1pY2i4n/vKs+JVLvKRVDyJN7iDa2IYmu2yhpRVsHmIDOkDyssnAZC2yZKthKOHF"
        "oM8vs33wNR4hIJJa6ZbWdvtKaB6DLptXJ6gg4rj5mmCkxem8ic/d0kqw84oiXfQyiXC/HFRxB5GAG2gEq20ZEbpC"
        "xH09KeoraeflhQiSrG7cCp2yrCIrDAhrMmNfibhWs7G1BuaVPsIa1W23HV9VY28nYYWcuGwMcG3/+E/B3V1NOGWt"
        "PnwTIFLb/MKvlIC4Zvf1KiJvr3Dm6KoarNCeroAY1mALLY3xhRyUy7E4lysiLf8nJBZXqvLVYPE2Z2+qkdUadq1J"
        "Rd0v161XJK1pDdG2RgVWE7bl2sJqnnEZA0LDgJU4YFkSQitKr/QY4GqGWld/Eq4w8v4iq8P/TMa3GfBtBnybAd8q"
        "YzUUXm7OQv7ZM8BXEn9Zc1XVttok31aBb00GuH+rG0H5FjaCVyxjiws0Aa8Bag1X1oDC5k2fjyzffFnCJJcDEG3O"
        "sFwj2lj+uCaP9yv+wxVolLVvkSu+xcVxrKlXLLfmekBc2qsB1DFYk0R0YlYv1fNaLSxpyLuYG8kSSRwPjgQjRoG6"
        "QiyABNQiEJpeX0lAhYvhJEwU8UBTVfB1kp9wSajnTbriYQ1j6+Yd0pTeXBSzQBEEFSMlI7lhYhAMQo1VJYPBgGgF"
        "vXwrmRUYVQ3EWM1GA+Ti3Ezs9yOdoc14ckwEjYEUBFenVkgkgrTc9rVppgJ1u1m2irHIBjNoWYNpLIM1sAJjLQOe"
        "TdN1BBXquoJU4igSIzEUJCpSZSiRbtYho0uou8w/X9fFcDcCfxbPfE0V4OTjZ37n+pt2v/HgTVv3h64li2VIMiCl"
        "AeY0ZW8XxLXtSLRm1z3gmlZSUG+roeLarDcAH6xIecvkFRBWWjUTA7G2Az016psGRGqidkmm1AuChh7dOGJ5jOoG"
        "UkXqea0unHk226XX3Q+8M+y9ZcfTS3Mx/sVvn7t77y07HvSy+Pk8dnNLlWmoxKgJuZLFHEnS9AKarFaspenbaeC2"
        "y/HEKzVzfTZgORXXVUmTpvApkmg6EZu0XU0IVEStidoh0yEkdVi8ZOnS+TJUl7TK04jYfFHOnKvyc09emszD0M8M"
        "5shWYKAGNsZf/1PfccvBW7Y+dODm/nXSn1lKcSF4TpYkMDe/QCdEgoBJakxVq48usrrZVxhIXbcYtEbQQwNa+XKh"
        "owYp26pxwySxDDyShQHUS1jdp1fspFzo1F997Kl46qvPnNy/58D1+6+7nsFCyYkvf/2Bz3708bfd+e6bFPB47MOH"
        "BXCR43Lsw4ez+95z/Cu3fuA77zr/1OyDMlztmOMixVBgZNswuUSCFYCjWmKhMXpoanbLFJew3M7zouCzptu0YaQJ"
        "a9AcQ7G2X0Kawm1SomagTp0ic+dLm52p4rmT8/c/9oW59416/Z/OXazePj+/8PBnP/r42wA++9HHnRf6GDgyfiRO"
        "TUzVt//41teN7gu3zpbndm/d3Z04eGiXbdo8rJ6GzD2pyRwpLlDLgMoSEjJUCryF0QRrK8wbcYbeMjDghLYRI4Em"
        "gla41wRTrBKCFWTSQSk9gtSDXn365IKefuLSJz73m0/f446I4He+9Y7Xbwq7vnDo0OTg/e93f//7mzdc9cvGx8e1"
        "bTTkO97Y2XfzrZtO3PLaPaBluDhjIS8KhjYnYr+i1gUWywVcMjR0wWKr/zVK1RrHsC5LIO5t+a5tuSW0TVeJoAlL"
        "FRkRLwOhLqgXhbnZ8+Tas83dfYOTJy52/+EvT739y5+ZeeDGX7ohv21L7pMT0+XV3nXVttKpqSkfGyPcMXa4ezE+"
        "Nfvq7d87c922zT96+omz+tiXT58wk5HuUEfyLkKocBWQiHnEiWhbYBXqtnFinQxYvltaL9AWO129OUViilogWoEv"
        "Zf7Mk+fliUfPPmELQ1tGh/Zm9Wz+a9KrP3Li4R/WP/z1vyqnp55NY2NjYfor0zBxjcnQ5CTp4vTBwZt3kdJ8+LuT"
        "j8zPnn9K7j/xaPWmVOYxWre2Shks1U1uoas9fW0VcaXve4NGoD1M1XSf+DI47QGRiFKQyzBRetXczJI98Zi9b+lC"
        "/z+cevzir//O+Od+9dNb/k01MTFZrtIzmZCr9Ql+kzE9Pe3bt6Of+PATp0Iv/6tX5T/wW1+dPb54YO+BvXsObL01"
        "71kqZUETVdO3Q4Z4bEJTSShlKwnrlQBvpAjBRTDRlaqW104go6N9og/hg6xemKmz6lL626mPnf7PX/nr038+3jZ8"
        "Xsu7/q+d1dPT+Pj4uN7/kQdOxV+McuK/P7O057tGQujV/1qLRZe8VlPDJCLkTZwNiNQtA7ytv1w7A7Q1e460rXdt"
        "UNXmBmIBtZy5mTLNnJ/Nnnt6YXIpZf/x1ttvlO958x3yoYkP1RtIkb75GBsbC5OTk3b4GDG7uDf66PO/dOA1+b37"
        "bur36KKli5h3EStQd4SSwCKIYcQXnhtkdb0c6C2vpY04TRQTIYlj2rhBwQmlwkLuZ7/+vD994vmP/eUH59/Dal/M"
        "unTumtPhycnJBPjBi9jfTJ5e3GTb/qioiwvdLEoRE5kukcWKLBiqikqOSg+VvPXXLXFrI9q1v61Z4xHzHkYHIzSJ"
        "jVQgSwhL5JmRZ5BLZl3rfwKo23MCL+2ZoeYl09z4hn9xx+6DI5/etq/YXcmce6yUAOaCs1pOs2UTJs2p0GudTTJU"
        "Y1qBVrhWbRRYQ3KiRXIf9pF8p3az0XftObjj2Qde9ed/f+ToS3xm6InNT+jkJKmsF2/RIrvOLVsUG1Khj1C0hacS"
        "kyVMB7hU7ZkB1jVdatBB04hNRXAnuBJTQWZDzD5rPP315/Xi2TqFcusjHvXzY9NjcnQDR+fWnaccO3Y4u+++4+kH"
        "79n3q7tuGB7ffXN/IW6qco8LMYUB7qlNipp2WSdgnrVG7NpGNAguuAdclltmFbWMUBd2+qvP+qnHzj+WLmZ3P/zM"
        "d04zNVWzwbHuc4PHjz9jgDz5pdmHhvcUKL073USjBO9kQfABwWvEml68xp1FgjV2ILQATXO6hJXf1NescYKl5j5r"
        "4v2QAsEiWmkaXCq1nkl/8PmPnP0op075+Dg6NbWxgCNsQAI4fvwZ/8F79unem0Y+v/vmzsnejrSovcXXVHGxNnFN"
        "Krg2jQgmoTFk2ngB09VOleW16eXrJo4IOBFTbeyINqGxSNQLz8352XOXvnf3DSN3fGPr6/7H1MdPveyHp5dhmRz4"
        "XeBdwB+tQEMvS8WDmub0+Iuq2/8jO6PeeoEirjYAAAAASUVORK5CYII="
    ),
    "p_idle_down_0": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADtUlEQVR42t2WO2xcRRSGv5n72LuPu7tev9drO8QO"
        "CbYSIjkoRQBFoiJCCGjoqIAWCdHRQEtJh4SERINooIACUYCQRVCkJJAQO4mwcWwZ27E3+969r7l3KJyOrBMnHVPO"
        "OfP/8/+jc87A/2WJR8jRT4rxsAT9xpkyc1NFnGIOKfYZpRR4bZ9us8cXi+vUOuGBWGa/wFDW1ikpqQznmB7PY2Qc"
        "pBSgNUJKgrSJnzE5MpDF1oKdbtD3prKfAsc0eOvUFEfGBzDcNGEUE4QxQZTgBwosE6fk8tr8BGcrpQNt7atEmpAe"
        "lnjdHmIvxi3lEIBGI6XE6/i0Gz1MV5PKH+x6XxLLtJgYH6PaaBD0Qkw7uq9x367QU6hQMVoqMdBIgK3Dk2TTLmdO"
        "nGfx+k9sbq+zslwFNEIIlEoolFIUh22emV6g5m8CNw9PIhDEseLEzGmenj1FEoJKEnQCpiGQpgCpyaSzJEn8eHZp"
        "rel6bUZGJnALReqtLlnHJmWb1NseKcvEsU1qWxsEoX8gidFn/6OsA+O5KpOVo3R8m+fe/RRH+ZQzCS++9yVBFPPK"
        "uTl+vvQdV1duc32jBfDxoZSoKKZVi7h5+waW43L+OMxO5siXBnnpWZu8uc2lq4tU7zbxOurx7FJRQrOWsHTrBm7B"
        "5OXTJjOVDI7rcmEhTbt7l4uX/6FXg14nefy28vxRV5+bLzOaz7Cy0sCxHSzLpN3pMlBKMTKW5sfLG9S7ARfX2odv"
        "KwDrNZ+R7SZ+oMjmLNARSoe4rkk3iri16XOn1qPlRU/WIKcLBjOjGS6cnUEIQaI1jmVw7e89flvaYrUe4yt9IFa/"
        "gLbcPOmpI1QqZYoWWMu/gNZoIZBxRDQ2SzR5kjtrd+hUq/TW1/riPdCu+coYTj5PbnwIrzhIYhqUJo9hWimkYRF7"
        "LRqFMl6uxPHRDsoS9Ai4tr71yEr0Vx+8w1OlAis3lvjWKNEcHOXDV1+gODhFOjtA+94qP1xZ4utff+dt0WA6n2Hu"
        "5BxvfvIZf6xt/gf3gUpUHKOSBOwU0fJf7Lb/5JuNZWzLwTRtoqjL6k6TcLNGvDCNNlxCpQ5XJ7vNNkIpNhot9O4e"
        "1m6dTf8erTDEjxVDTpqOp8h1FHdrBQzbxNipEsfJ4R5e3J9Cr5fLzBfyGELy/fYOVxp13p89hm1LYiPh81tr1MPo"
        "QLx+dSL2By10wpB7PQ8pBF4UgtbUvB52KNES4kQ/tBz6FmOyf0h7StEMAqQQhPF+S2+FIZaQgCbRD/vMwL/lUZmK"
        "MIc1YQAAAABJRU5ErkJggg=="
    ),
    "p_idle_down_1": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAAD4ElEQVR42qWWS3NURRzFf933NXNn7kweTAJJJEYk"
        "CBijRVmUopYLla3lWt248mu4YOEHsPwKimXJQlYqhWX5qkIgBAxCwElCmMm8H3fmvtsFRhcyGRh71dV965w6/3PP"
        "qRYMX2rIveD/fvD8fF5l0wZm2vqHUwhBGESEfsjv9zo0e+GeOPowFScWxnn5mSlSEw5SCpRSSE3itnq49S4ffbW2"
        "q1Y8rhI146R448kCi0sFpg5kiWOFEP/CKQUqUVy/dJ8bWy0uFKsD8eRAibpk4UAWSxfEYYwmBFIIpBRIIRFKEUcx"
        "s/tsJvLWnuMYSCJ1cKY0vH6fTs1FNzR0XUPTNQxLI/QjGuUWVg7SOclIntgphxOLr7Gyfplas0LlkovaHVWiSKUl"
        "pi04evBFmt42sPn4JIZmMJmfYnJiPwiNWhAgBEghCMMEJ2vijBtM5qfJ2u5oSoQQxHHMc8deIpfP4dgmXhARRgmO"
        "beIHEW3XI263UUkymid932Vl/ReCsEuj7fHBmS84f/EKtXKJDz/+krPfXSNrW9zcXGFzZ300Ej/0uLN1i1anQb3V"
        "5NyPv3G7uI3fc/n6hytc/eMuUdBnY/suO/XSSIlXc/k07y4fJD1hYDsmvV6XV06e5sihZT479ylB6AOSfiXg6laL"
        "c2vbA/EGeSIMDXWz1uBwNk8qFPTaMTdW1yjdq9OouGgGpDI6dxpt2oG3Z0UNNP5uvS8yKaVm5xzGEkGnqVitr5Ek"
        "19GkSW7CIu1Iiu0uTT8YvSAFqKMFg6enbU49O/93d4GpS25u1bh6u8RqKaQTKtQoSsxMRomUTVjI03RM/qx2eFBd"
        "AkMklCOL3vRhZFzH6PkEzfpj50ShG0wePY41O0efmO8vfL4bIAgi9MVlzBdeZWzsFmJrk6BZH9jEDztUZ957m4KT"
        "pVza4ad0AS8/zvtLMzj5aax0jl5jg583qny7XuYtf4eCLpk9MMWZs+dZ3fjvX/bQnBwsTHJsZop52yBpVKmXSnjp"
        "MXpWDtfM0s9M0vUiGhtFpqXi0FiG5YUn0DX56OMyNImhSay0TXnlIpcrHT6xHaI4JkliTDtLeeUypUu/Er3zJqZl"
        "YegSMcD7h56eXFxQAoXf92i0PBA6R44/hSYEQgGapHy/ylZxm0Ihg2UZpFJpipUam9WGeOTE724OZ8aYydjsz+u4"
        "UYyXxOyzTFr9mGo35lq7ghfHe+LJPfIjAJbyNqfGHRb1DPcaLt8US0wnJkvZDK/POdi6NjRzwx4SuGFIy/eRQBBF"
        "AHQ8Hz+SKAFRnAx9Uw0l6YYhNd9DIghUghDQCH2M6EH6E6WGkvwFmxqsbeVZVp0AAAAASUVORK5CYII="
    ),
    "p_idle_down_2": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADn0lEQVR42t2Wy29bRRjFfzOee319r6/tOO9H3YS0"
        "oQQIlVpUUBCqBJuiLqD7IlZs+Rdg0z+AfwCJJSskpC4QKoKAUHkEKaSESlFQnEcTksZ27Bvf97BIyobYacKOWX7z"
        "6Zw555s5Gvi/LPEUPfq/YpzUoG9dHWG6UsIq5ZHikFFKQbvp4zUO+GRulb1W2BVLddroc0ydlZKx/jznhwtkbAsp"
        "BWiNkJIgp/BtxXiPg6kFW17Q8aSykwJLZXh3psL4cA8ZN0cYJQRhQhCl+EEMhsIqu7z9/CjXxspdbe2oRCrI9Uva"
        "3gFiJ8Et5xGARiOlpN3yadYPUK4mW+juekcSQxmMDg+xW68THIQoMzrSeGhX2I6Jw5jBcpmeegpsnp7EyblcvXSd"
        "uYV7rD9aZfn3XUAjhCCOU4rlLKV+k+fOX2HPXweWTk8iECRJzKXJy0xdmCENIU5TdAoqI5BKgNTYOYc0Tc5ml9Ya"
        "r91kYGAUt1iitu/hWCZZU1FrtskaCstU7G1WCUK/K0mmQ/1Dx4Lh/C7nxp6h5Zu8/P7HWLHPiJ3y+gefEkQJN2en"
        "+fr+F8wvP2Shug/w0amUxFHC/l7E0sNFDMvl+rNw4VyeQrmXN14yKahH3J+fY3e7QbsVn82uOEpp1FIe/LGIW1Tc"
        "uKyYHLOxXJe3ruRoett8//M6/p7Aa6Vnj5XXJlw9+8IIgwWb5eU6lmlhGIpmy6OnnGVgOMeXP1VpHAR8t9I8faz0"
        "Ooau1n0GHjXwgxgnb4COiHWI6yq8KGKp2ma11n6SXadW8k9EVAqSyQGbG69MIhCkWmOZGRZWdvjhwSYr9RQ/1l3x"
        "jivqO7ffoc+x2PhzlV8Lg2xHEaWlbw6ZhUREAcHwRfzKDK/W1hh0LCrjFe58dpfF6ua/cI+1q9JfZqK3iO21mG+l"
        "7OwHJEb5SJ5AyJgwNgjqHqOlApO9RabGx1AZ+fQzMTISJSWmlWX93resPG7Rd/s9klSj0wTDdtj+5UfW7n5OcutN"
        "DKMPQ2UQHdw/tnptakILNEHbp9bwQWSYmp5APoHJSP7aesxGdYv+Ppts1sCycqzuPGZttyZOPfiLTokRx2aoqPDi"
        "BD9N6DNNGn7Cbivht/0d/CTpiie73DoB8GLRZrbHZUo5bNQ8vlrdYkhnmcnnuT5WwFaZE9+cOukT0ApDar6PFIIg"
        "PoyPut/GjCRIiJP0xJ/IiSQHcUwjCJBCEB7Zsh+GGEICmlTrE0n+Bhl4ePUciH6tAAAAAElFTkSuQmCC"
    ),
    "p_idle_side_0": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADZUlEQVR42t2Wz2tjVRTHP/e++17y8qNJmrRNKbWZ"
        "zmilHaaM4g+cwjguREQQFAQFNy5dOQv/ANfuxJUb17MRhhHFleCPhVJBxHGkbYy1pGkb0zRJk/de3nv3uhhG3CTT"
        "yey8y3sO3+8533M458D/5Ykz+JiHxbifg3n96QVWF/O4hczdD22QlsDr+fQ7Az79dpfj0+FYLDXKUEo7JmlZzGWT"
        "zOUSKNfCdhSWshBCELgKL6W4WJlmv+2xU++MjFSOyiBhSd66OM9sxqEfRBzV2/R6PpE2eH6IURaJXJrrb6zz6pXK"
        "WFlHkTCVneKFay9ClKKx1yGRtBkOAjrNLpaSKEsipaBRb9NqdsdqPlIux3Z4ZGGBrVqNIBgSBgYhNTo2eL0QIQVa"
        "G6LekGAQTUYCcNrv88Sldbqn5/js1i2mZxOkpxTVH/5GawMCXMfm+NibnERZCj8MSDouG888S76UI5vPMLwUozWE"
        "cYw19En8usNX1e8enEQbjRcMGPg+tlJcWF4mX5whk8vT7vVJOArXURzVG6R3W5Nl0ve6/LLzDZ1BQNrNsn7+CpaU"
        "eEHI1Xc/4eUnF3n/tXXe/vBrqof1CUn8IZvbh2SUTTEr2E1v0Tytg2Xz3GMRa+dSpAszbKwqUgn4+a9JSIKIzWqT"
        "lUIBEQi0ugPGIIXk2iqsLLs4mRxX12x0LMeSjB0rlhRmteyyVHBZKRTJTtsk0xb1P/tYUuE4DoqQ2wcdbt5pjMQb"
        "212xNhydDtEGXLospjIk0y5u2sJoTWwGHHUD+sNw8hYGxGE3Mh1PoyxNbibBop2lVJZIcTfon35sceIHkw3IezMs"
        "VVnGdhx+2/qdODqgcdSm54fYloVjK/pegBDjt4EcZ7xQzPFUZYHL55cI3QxdJ0/LLlJcWsHkytQGinKhyHxueiK5"
        "zOPlEh+88jzl+TlOLJvtroc7W0bNl7n+5kt8+f0mH934nPcuL7G9u8cXt/fNAxfeGIjiGC0lRDFqu0au3WKqucvN"
        "ZpXqfovC3j5irQxCTFZ4bTT1kx6Be4wfakqDAcVOTDbqsVn7gyDQlAaG/dYJJ57/cOsXoGDbvFOpIIXAj2M+rtV4"
        "1HXZKOS50TigH8djseRZboB7YgtjEIDRGmPM/U+MM7bwf2pkiAFtzL8pGnM2ln8AGFxogVVU+HMAAAAASUVORK5C"
        "YII="
    ),
    "p_idle_side_1": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADkElEQVR42q2Vy29bRRSHv5m5c32vrx+xnTgJTeVG"
        "AUGkhAIq5bFBpAjEH8GfgNQ9G2DBlg0LdqyRkMqGl8oOkUqooQ2PJn2EpImapDSJY8fX9n0Oi5SIjePGYZZnzpzv"
        "/M6ZOSPov0yffcFpHV6oFU3O1Wg3gxSHSCMgDmOiIGJp84B9Pzo2jtVPxYXJMq89N4JTziMEGANKSfxmG7/e4uMr"
        "y/+qFSdVYsZzGeZqZSZqecolhzg25IayuHmXNE4wxhAnKYkRLK7s8sX3yz3jyV5018nw+uw0nnbp+BGkKUkYE3dD"
        "hBAopbC1RSVr4VrHV70nJJ8rMPfGJYizbG000RmLoBPS2GmhlMTSEmVJ6jsHNOs+A/XEYPDbPi8+P8u52gQLi9fJ"
        "FS1cz+L2jQcYc+ijgWY9GAwiEBiTUhoq4WQy5JwhSsUsuaJN5PtHrbYw2DodECIEtpWhG3XJOh7vXJqjWBmmMFQi"
        "n9VESYrfjdDtBlfmF/hq8a+TQ9pBi6X7Cxx0Ahw7y9nqFFIIgjDig8+/4/xkhXcv1Pjs6xv8em9lMCXdoMvy+h3C"
        "MKHoFRgpnqEb+HSShG/mFxHRFG/PjvLzH6vc294+FqJ62D8EQ6cTokMbnQj2401WN25zf2OJi1OGuYvTTM+8SsVa"
        "Iqub/L7RBPjoJEpEnBhz52EbkSgikzBhGVxPYWcU7WbCyt012gdX2d1uELQHbLwfpsIPU+PYPqlM8dBI5aBtSatp"
        "2N9d49atu+Rdl3Yr4TSzS6zvhGavGWPOpJwvDzPquJw9J5BCIqXg6s0N9oLg2GHbD4IuD4MSrO7VyedbKCmJkhTx"
        "OKQfRCQmPZUS442PY3s5HvxyDdbqPNpr0gkTlJRYSiGlOAKeFGKerpZ57+VZxmpn8S2bT1otctVh3NFhLr/1Ctd+"
        "W+LLH+d5f/optv7e5fr6zZ7jvqcSJSTPjFYYLxdoKE0mn0cWSqT5Ch2nSOSVYahKtViisd8adKyAlhKtNZbSJI+N"
        "YZry6bc/YWuLyelnydgtrD716rk7VsiZ0bxH1nMRymKzHjJaKVAa8tACGu2IR80AJ9onDAP+3NoRg/7xBsCRihmv"
        "xEjBpuBZ7EcRvh/TOohY6jYJDm+XOPGn9d8kspbizbESM16OaqL5YXWbh36blyo5bNUvxBO8E4DUGKQQiKOsDMIY"
        "pDGkxvw/ECEgMCkCCE2KkgIjIMQ8yXH+AVELcW3Q4Fg2AAAAAElFTkSuQmCC"
    ),
    "p_idle_side_2": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADTklEQVR42t2Vy24cRRSGv7p09/R0z93jcWwcEhNh"
        "cKxYJOIiEikyCxZskACxAPEC7Fiw4hF4AzZIPAAIZZUVEiAkC5AQAiwlthyDJr6O7bn0TN+mi4UhYjMTe2BFbUpV"
        "p/R/5/w6OgX/lyXO8Mb8W43HPTBvvjDH0nwZt+KfXmQGqQSDbkjQ7vPpN9sc9eKxWnpUYMqzTU4pGoUcjZKDdhWW"
        "rVFaIYQgcjWDvGb5UpWHxwM2mu2RmcpRFThK8s7yBaZ9myBK2W8e0+2GpJlhECYYrXBKHh+8vcLrNy+NtXUUhGKh"
        "yCurr0KaZ+ePNk7OIu5HtA86KC3RSiKlYKd5TOugM9bzkXbZls3FuTnubW0RRTFJZBAyIxsaBt0EIQVZZki7MVE/"
        "nQwC0AsCrl9bodO7zOd37lCddvCKms21Q7LMgADXtjg6GkwO0UoTJhE52+XWiy9RnipRKPvE14ZkGSTDISoOcX7Z"
        "4O7mt+eHZCZjEPXphyGW1lxZWKBcq+OXyhx3Axxb49qa/eYO3nZrskqCQYefN76m3Y/w3AIrT91ESckgSrj9/ie8"
        "dmOeD99Y4b2Pv2JzrzkhJIz54f4evraoFQTb3j0Oek1QFi8/nXL1ch6vUufWkibvwE+/TwKJUr7fPOCZcgUZCTK9"
        "DsYghWR1CRYXXGy/xO2rFtlQjoWMHStaCvPsjMuTFZfFSo1C1SLnKZoPApTU2LaNJuHX3TZfru+M1BvbXWlm2O3E"
        "gCBHh4t5n5zn4noKk2UMTZ/9TkQQJ5O3MMBBL6UXZQgxpFx3mLcK1BoCKSRSwo9rLU7CaKIBaa7Uq7z7/DKN2Rm6"
        "ccJHn31BNtxlZ/+EOM0Qf0kOopReNPx7dp3PLiUli40ac0/M0IpTUtenY3scapdEGISAzBguugABG4et89slBFhK"
        "oQTY+Tyz15/Dn5nF1OqINEVIgcLwltNn/f4Gaw++O393zRR90yh45D0XITUPj2OmpwpUSx5KQKefcNiNceIT4jjk"
        "t92WmPhnBMhJxbJXoV60KXqakyQhCFJ63YT1sENksrFa8izfc14rVi9UWfZ8pocWd7d22Qv63Kj52OpxEmdo4dNh"
        "acAYxKN0T8/GmNPYfwF5BPrHbgBzBgDAn//AWFBTDIruAAAAAElFTkSuQmCC"
    ),
    "p_idle_up_0": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADAElEQVR42t2Vy24cRRSGv1PdMz0Xj8dxnHjGlkZI"
        "uSBFSGx4AbZsEKx5CCR4Cp4BhHgDFuxByooFYpVFvHEcQczYc+m59PStug6LnjixoD3OsKN2pS79X59T/38K/i9L"
        "bnFG/6vGpgP6+UdHPBns0djbwUhJNEaIFwnRbMX3T8+YLLMbtfyqD4fdQHcCn0Gvw6C/S63dQERAFTGGtOmTtHwe"
        "9zucT2PORqt3rkQfHLb5+pPHaKtJrVnHFe7NaQURUASJVvz6/JLvfnlRqWeq6E4hygoKVURKUSOCEVnvS704K0it"
        "u7Hnle1yTrGpw6SWWs3DeAbVNx4oCofNC2zmKHLdDmIzx8WfCe3U4mxO994eAiiKMYZ0vmI+WbK4zJlNsu0gpYsg"
        "mlucTfG8BSAlxBOWYUY4yjBOMEa2g6CACMnKUuRKo1X697WFo7klmlt2mv7GoPmbcuh5gipcnqfXLKkKXk02JvUW"
        "kLINqnot9/qOI+NGSOEUp2DesuwVSBVVKFTRDfVU5UReLRL5bXhBXFgCz1uL6hXAiBD4Hs/GE8J8td1YAXgxTWh6"
        "K1xH6dRq1wCRtSyznJfThCi327fr5STDIySxCR/2elcX7nuG2TLiZDzmdGxJrG41hbXe6dAdvMf94yO6dSF49rSE"
        "iEFsStZ7QDr4gFenpyxGI+Zn1bPrXyt5uL+L2dsn7x/j3zkgFyXbOVj/lgGbQucAOndpHSY0jKEXhZyMwltXot98"
        "+jG1+31+SJsERnAiqPFLF61DatRhtCB1wvskfNFI+OrHnzkZjv6h61dN4CSOGQ1DOheXBPGKe3dbeK+DKDBfWWbL"
        "jMVxn3k3oOg1rw3QjZBJnJDaKfPhjO5fF7TjmH3tEFlL4goOgjosc9JZwtCDcdbmj8YdXAWk8uJlnezPjo54sruL"
        "EeGn83N+D0O+fPiIoG5wPnz7/JRpmt2oV2Xh9UMLyyxjEscYEVJb5iFMYuq5QU35rmyaMNWP1rr9sbXM0hQjQlYU"
        "AMyzjJoYQCtb9Pb6GxDJgjtJ4gjFAAAAAElFTkSuQmCC"
    ),
    "p_idle_up_1": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADMklEQVR42qWV3W4bVRSFv33OzNhjx8ZxYkdNFIUK"
        "VKUgQIUbhCokeAregnfgLXiIihfoFTdccAeVQK1EiGhK2jgee+zx/JyZc7hwHAUltttkro72HK01a6+91wjrH7fm"
        "vXDXC48OOm6j4ePV/cuaVgqTG4rc8MerCaPErMTx1qn4/H6Hrw771LstlMxlKaVI4hlJNOWHn/5cqJV3VeLe7zX4"
        "7st9ur0W7XY4R5EFnOCspaosg9cxv/8d8eTXk6V4S5UoEXY3Q3To4/kaW1lE5hjOOcTTKK3ov1ejFa5uiLfKbWMt"
        "csV259y1RpTWUVl3OxJTWAavchq5ozKGZrs5b4YDUUI+y0nilOS8II7M7Uhs5cjSCjfOUQJBrXZB4lBakSUFk1FG"
        "nlhMYbn1dGktTMYleWrRetEy0BrikWH4JqdZ91BKuMsIIzJXFZ3lV2qCKSyymOk1z0qShdHWOpK4vEYuAvYtWLxV"
        "CnytMJXD4VBabvwIXym0rG6XWsYRaOFFNCatSrTI/8Z3cVYiHI+nTMp8ZUQtI+EoSuVFFJOYCkThLsAvW+jAIRzH"
        "UwZZevuAFHCH2x4HnZCH/Z3LJfWV4iSOORoOeXZqmJYOtwJrqSdBs+mk3qDa6ZBs+PybjOZrIoLnLJEXku8+QFfn"
        "+GlOMRq+s/FOPI/+w4+o7e2TK8vzn5/MA1IUFCl88Aj18WO6refok384Hw2XJvFNRff911/AVo+nfpdG4M8vJeOr"
        "YwVBHak3SQrDXjHl2zLix19+46+z4TXcG5XsdlqoTpsqthRpCqII2ttzRy6ivioKqumEUjQN3+Nwexu9ZPNvJPE8"
        "j9IUDF4OqCmHDmr0mhsXxju01sxmU+LTU3JR7LdqBFu9pc7fWP90t+8yhKPU0AtCOmHI3r1NtMil+dE44Www4bWZ"
        "URfLQejzcjzhTZzIW/8ZF4cPwxa7YYN7WzWSsiKzFdu1gFFSMogLniURma1W4qkVCgXgk80Wj/ubPPCanEQJT49P"
        "2bEBn7VbfHO/S93Ta3dubQrPjGGcZSigKOchOcly8lLhMrDW3i2FAabGcJ5nKITCWUQgMjl+KTgH1q1P4f8AIPZ6"
        "jtACAZYAAAAASUVORK5CYII="
    ),
    "p_idle_up_2": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADCElEQVR42t2UzW4jRRSFv1vV7badODbjJJMETUYI"
        "FBASwwLEDiRYzpIXYcPLsEC8CEhIIKHZDtJIsyAQKckk8U/8k7a7u6rrsnAmo4jYTjI7atXVdXVO3VvnHPi/LLlF"
        "jb4txrIC/fbzHT7ebVFtrWJkxmiMMB1npMMJP/12QP+iWIgVzTt42Ex0NYnY3Wqwu71GvFJFREAVMYa8FpHVI/a2"
        "G7w6n3LQndy5E33/4QrfP91D6zXiWoVQhjfVCiKgCJJOePayw4+//jMXz8xjDwppUVKqIjIDNSIYkcv9DG9alOQ+"
        "LJz53HGFoPg8YHJPHFuMNai+0UBZBrwr8UWgdHo/El8Ezo4yVnJP8I7mRgsBFMUYQz6aMOpfMO44hv3ifiQzFUE6"
        "8gSfY+0YkBmJFS4GBYNugQmCMXI/EhQQIZt4SqdU6zP9vpZwOvKkI89qLVpqtGiZD60VVKHzKr8mSVWwsSx16i1I"
        "ZmNQ1Wu+1ztGxkKSoBAudf5asldEqqhCeYvcmecTOR5n8uzwkGlRkETRJaheERgRksjy58kpg2x4z1hZX9N+vcWJ"
        "KynTlLUkuUaQOs+Fc/QrTYbqgemdO9HzHAYbH7I/cez3ehhjMcYgYoisZZhnvDg9o9t8RDduL0zrm1rU7776DNob"
        "/FJpU1ePTQfUXvw+OxSD+By3/QHF40+YYtkpM752fX744zn7nf5/cG8c106rgWmt4YeePI4hXsGtrl9eS8A7ymqT"
        "YKsURU4tsnzUXsfOMeWNJFEU4V1B96hLIopNEja/eIoye3wbxUw7p4z+ekluIh41Eirtjbkvf+P/JzubmiH8PXVs"
        "VOq0alXe3WphRWZGNML5YEKnN+bUTahK4HEt5nA45myUyq06eX58dvVdrznWneNBXJD6kiyUrCcVSD1lWnCcntML"
        "Jb0FlzYLOhSAJw8afLn5DnvRCkfnKT8fnLAVEj5tNvjmvTbVyC41/9J0u8gL+tEUI0LuPQCDbErFGTAQQnjb7IKJ"
        "9wzzHCNCUZYAjIqCWAygBF0ekf8Ck4pqReGeLi4AAAAASUVORK5CYII="
    ),
    "p_run_down_0": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADjklEQVR42t2WyYtcVRjFf/e+oV4Nr8aeu3ow3WqS"
        "xhhIJIuIBF0ZFCQguHIjuNSVOxdm7c5/QBDc6kIEcaGYhkggNpj0kEClJ3pIp4rq6qp69d6rN1wXaRdCqjrV2XmX"
        "9/s4557D/Qb4vxzxHDnqRTFOSlA3Lk9wfjqPlc8gxVNGKQVuy8M56vDt4hb1drcvlt4rMJQ2VUJKysMZZsazaCkL"
        "KQUohZASP6njpXRmC2lMJXjs+D1fKnspsHSNjy9MMzteQLOTdIMIvxvhBzGeH4KhYxVtPliY5Eq52NfWnkqkDslh"
        "iet0ENUIu5hBAAqFlBK37dFqdNBtRSLb3/WeJIZuMDk+Rq3RwO900c3gWONTu7puSNgNGS0WKTRiYG9wknTS5vLZ"
        "ayze+42d/S0qqzVAIYQgDGNyxQT5YZNzM5eoezvA2uAkAkEUhZydu8gr8xeIuxDGMSoGXRNIXYBUpJJp4jg6nV1K"
        "KRy3xcjIJHYuz2HTIW2ZJEydw5ZLwtCxTJ363jZ+1+tLovW4/yptwXimxlT5DG3P5I1Pv8EKPSZSMW99/h1+EPHe"
        "1fP8fucnlioPubfdBLg5kJIwiGjWA9YeLmNYNtdehfmpDNliiXdeN8nq+9xZWqR2cITbDk9nVxjEHNVjVh4sY+d0"
        "3r2oM1dOYdk21y8laTkH3L67S6cOnXZ8+rby5hlbXV2YYDSbolJpYJkWhqHTajsUiglGxpL8enebQ8fn9kZr8LYC"
        "sFX3GNk/wvND0hkDVECouti2jhMEPNjx2Kx3aLrBizXImZzG3GiK61fmEEIQK4VlaPy9XuXPlT0eHUZ4oeqL1Sug"
        "DDtLcnqWcnmCvAHG6h+gFEoIZBQQjM0TTL3G5sYm7VqNztZGT7xn2rVQHsPKZsmMD+HmS8S6RnHqZXQjgdQMIrdJ"
        "IzdBJ1Pg3JjDk67bp96fTaK+/Oh9XirmqCyv8IMGzdIQn31yk3xpmmS6QKv2iF+WVvj+1l98MVtkuVtn7f6AXziM"
        "IsI4BjNBuFah2rzPj9trGKaFrhkEQYf1gwZqp87XYRPP9wYfWk+OWogoYrfZJnx8gDqos96p4gQB3TimkDBpdyKS"
        "7YBVr4mvTlcnShxPobdLJeZTKaQQ3Do8ZLXd5sPRUQwpUAp+rlZphuGpxq/4d8ytO47adV2kEOz5PhpgGwaWpj33"
        "tqKflLDp/bfDJqQkZRgkj0mkOHnh+Qet5X3fR5VAWQAAAABJRU5ErkJggg=="
    ),
    "p_run_down_1": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADx0lEQVR42qWWS28bVRTHf/fOwzMTj506tftImxCV"
        "BlqgLaqg4qEiJCSExIIPAGLBiq/BIgs+AV8BWiG6oGKBihAUUaRCG9KSPtI0TXDsOn5k7Bl7npdF2lXrpDFneefo"
        "/5//+d9z7hHsHGqH74L/m3BquqjytoFh55Bii1IJSKKEOIz5p9ql48fb4ug7qTg9s4c3X6xglVzEIygpJf5mgN/u"
        "8cV3i4/Vit0qUQddi/eeKzP7SpnKgTxpqrZIHsEpBSpT3Li6zs21TX5a2RiKJ4dK1CUzB/LkdEEap2hCIIVASoEU"
        "EqEUaZIyudehVMxtW46hJFIHt6Ix6PfpNn10Q0PXNTRdw8hpxGFCu75JrgB2QTKSJ47lcnr2LPNLf9HsNGhc9VGP"
        "S5UpLFtiOoJjU6/RGVSB1d2TGJrBRLHCRGk/CI1mFCEESCGI4ww3b+LuMZgo7iPv+KMpEUKQpiknjr9BoVjAdUwG"
        "UUKcZLiOSRgleP6A1PNQWTaaJ/3QZ37pClHco+0N+GzuPBd/vkazXuPzL7/l3KW/yTs5bq3Os/pwaTSSMB5wb+0O"
        "m902rc0OF377k7srVcLA5/tfr3H99jJJ1OdBdZmHrdpIHa8OFW0+PjmFXTJwXJMg6PH2mfd54chJvr7wFVEcApJ+"
        "I+L62iYXFqtD8YZ5IgwNdavZ5mi+iBULAi/l5sIitX9btBs+mgHWmM69tocXDbYdUUONX271xZil1OQhl/FM0O0o"
        "FlqLZNkNNGlSKOWwXcmK16MTRqMPSAHqWNng+X0Ob708jZQCpcDUJbfWmly/W2OhFtONFWoUJebYmBKWQ1wu0nFN"
        "7m902RpdAkNk1JMcwb6jyLSFEYREndau+0ShG0wce4nc5GH6JPxy6RtAoYSEKMGYPYHx6lnGx+8g1laJOq2hk/hp"
        "h2ruk48ou3nqtYdctvYyGC/x6akp3GKFnF3Ab6/y+/06P95Z54OoQdmQTO6vMHfuIgsPnrxlT+2TqfIExw9WmLYN"
        "rK5HXG+gwpS0H5MEESrKyLwe2XqN/RKOFMc4OXMYXZPPXi5DkxiahmFbpH/MU39Q5/y1ywiVgVIoKWn1YsJOhPzw"
        "dUwrh6FLxBDvn3p6ZnZGSRR+0GdvLHAUFB2TRd+nGoa8U9pDlij6UUpVz8hMjTHbYaXRZHWjLZ5JyZXbyzx+BN8t"
        "lajYNkQpPb/PehDgGRamFGgCbtdbdNN0258e2vGPVhRVtm2mCwU0IbjRDyAI+KG5QbaLZWSnRUIseJ5a8rfei2YU"
        "AYiM3YV4hhy1y/wn4j8Tt6O9QXLNnQAAAABJRU5ErkJggg=="
    ),
    "p_run_down_2": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADmElEQVR42t2WOWxcVRiFv3vfPjNvtsTLeBsTG2Ic"
        "JQQSlCIERUpFhBSUhgbRQUtDSQEtJRJCVEhUNKnSIAoWGSVEigyJYicRTrxgHFsezT5v3pu3XApHAgmNzTgdt7z/"
        "r3PuOfqXC/+XI/5DjnpWjIMS1NWzY8xP5bHzGaTYY5RS0G35dBoeXy2sU2339sXS+wWOpk1lScnEUIZyKYuWspFS"
        "gFIIKQkcHT+lM11IYyrBdifo+1LZT4Gta7x7aorpUgHNdeiFMUEvJggT/CACQ8cuurx1YpxzE8V9be2rROrgDEm6"
        "HQ+xG+MWMwhAoZBS0m37tOoeuquwsvu73pfE0A3GS6NU6nUCr4duhk817tnV60ZEvYiRYpFCPQG2BidJOy5n5y6y"
        "cPd7Np+ss7JcARRCCKIoIVe0yA+ZvFg+Q9XfBO4PTiIQxHHE3MxpXpg9RdKDKElQCeiaQOoCpCLlpEmS+HB2KaXo"
        "dFsMD4/j5vLUmh3Stoll6tRaXSxDxzZ1qlsbBD1/XxKtz/3HaRtKmQqTE8do+yavvv8ZduQzlkp4/YOvCcKYN8/P"
        "88Ot6yyuPOTuRhPgk4GURGFMsxpy/+E9DNvl4nGYncyQLR7h0ksmWf0JtxYXqOw06Lajw9kVhQmNasLSg3u4OZ03"
        "TuvMTKSwXZfLZxxanR1u3P4TrwpeOzn8WHntmKvOnxhjJJtiZaWObdoYhk6r3aFQtBgedfju9ga1TsCN1dbgYwVg"
        "veoz/KSBH0SkMwaokEj1cF2dThjyYNNnrerR7IbPNiDLOY2ZkRSXz80ghCBRCtvQuPN4l5tLWzyqxfiR2herX0AZ"
        "bhZnapqJiTHyBhjLP4FSKCGQcUg4Oks4eZK11TXalQre+mpfvL52OZrk5bEhvFyRxNApTj6PblhIzSDuNqnnxuhm"
        "ihwfaRMZAo+AO+tbgymZGz3K51cv8UVLp1Yc4aMrF8gfmcJJF2hVHvHt4hLf/Pwr78k65WyK+ZPzvP3pl/y2uvkv"
        "3H5KRN3z1YfXfyTQs2QyLtf+WMYyHXTNIAw9Hu/UiTarxK+UUZpLL4oG75PtZltsN9vqObNN1rZZa2zhRRFBEpM3"
        "LVrdCKsdsTudw7ANtO1d4jg5XHVdKBQoOw6aENxsNPjd83inVMKUe5V2bXuH5t8qxMB9ApA2DAqWhQQsIVBJwi+1"
        "GvLpKoyVOvCxB5LYmkbGMJBCYGh783TF8/65aw/8rfwFyLt1Nr6i5LQAAAAASUVORK5CYII="
    ),
    "p_run_down_3": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAAD1klEQVR42qWWy29bRRTGfzP34etHkziukzRtnLao"
        "DTQ8WgmJFUhIICEWrFAlJMSyO5b8FUhsWLBBLNijCtSyaKlAFZBKJa0aiIpo2jRp7KR28Ov62tf3zp1hURap5CbG"
        "zG7mnJlP5/vmHH2C/Zc5IC4YYtnPCsxMeOZkMYvjOdiOhTEGEBhjiHsRjU7EarnN/wEx2ZTNR6+XSI3nSB/y0IlG"
        "CIFSCVGjw6XlMqvlthmmmkEg5t3npjhVmoDxHKGGvh8+IU6A0WDn0rw0XyTdE3x/v2qaYbwvdXLQ4XQhzXTeI4kT"
        "BCCFREqBFAIpBSpOyKYsjs/kEPJgugamZPMWTlpT32mhkwTHtbBsC9uxsCxJs+qjVJ9DRQshxWiaLJTOcnTCYeXB"
        "LR6t7RL19ZPHDEgp8HKa2eIcJ46cxrU3gei/g4xl8xQmshQLR2gZRc/E2LZEa4OQgslJh0J+hvxYESmt0SrRiaKQ"
        "n+bt4+cZy6SwbYnfi/FcC8eS+N0Iv9mi02gghxBlYMb98l3WK3+Sy3h8cXGJTz6/RLde4+vvlvj4s2+JFbQ6u6w+"
        "uEmsotFAtmtbbFU3UVGPpd/vcfXGHyT9kJW/Nrj8yx2Crk+9VWO9ch+VqANBBn0N8+ErJU5O58gWXZSKGR+b5Px7"
        "F/j15lXurN4gk8nRafYJ6jFfLq9zUJ8M1KTWDXDahheKeXodRRS0uPbjD1S2H9L1E9IpRSsMWa/7OLY4cIYNAhHl"
        "IDDahTOiQDfQdP02la0rWJaDZdtMFgStKGat2abWiQQjTlFz2JOcmXF4deEoc1PjxEojBYSx4ueVDdaqIWsNxaiz"
        "CzdfQOQ8gqk8lTAk3mmijEBiiA208/Mo08MVbaL67mjCH375HGNHZjk8f5L+0mXU1gNwLITW4Hpk3voAvxPQ3KlQ"
        "u/0bqtfbt6K9AfPmi6e58M4bbD6qUMbhmlvg/cVjLB6dIpufo+vXqDdqfHV7g1LQ4FzYYPbYLKuPKnx68cozgZ6i"
        "K+U6nD1Rwmo1idohansHPV9A9xNU0EeHCkJFvF0la0fMH3JZmJth1+8Mr4kUAseWpNIelHcJf1rm+t1b3PIspNZo"
        "IdAI6pttksXjOK89j2tZWFIOr8mp2SkzPT6GHwSklGZGSbKeTYTmer3BQjZLyfNod2N8CxoO5DIZ+knC8trGcM14"
        "r1IVa5WqMcCU6zKXnyDsKXyVUOt0mZc2nuWSSVk89jus7LQQQ7gNe4A9EQDVKOKbx1Wzd8BNeh4nJsbBwGYUP5U/"
        "klvZS6f+d/Ow2zV/VyoA+Gq4Rhw6aR8fNtT9fwD1+7HVYsFKuQAAAABJRU5ErkJggg=="
    ),
    "p_run_side_0": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADbElEQVR42t2Wu29cRRSHv7l37r179+7TzyTWBtsB"
        "W7JDLCcSRMRSlBQUNEggpUBC9HQU/BX8BzRUtEEoDRQo4iEkkIVCFCfI8RJssl4/srvZu4/73BmKkHI3eNMx1Wjm"
        "zPnm/ObMmYH/SxP/wUa/rI8XGej335hjpVLCLeeeDSiNYQqCTkiv3eeLH3dpduORvuSwiSnP1hnTZDafYbboIF0T"
        "y5aY0kQIQeRKgqzk/PwE+62AnVp76E6NYRE4psEH508zk7PpRSlHtRadTkiqNEGYoKWJU/T45MYa716ZHynrMAiF"
        "fIHr196GNEv97zZOxiLuR7SPfUxpIE0DwxDUay0ax/5IzYfKZVs2Z+fm2H70iCiKSSKNMBRqoAk6CcIQKKVJOzFR"
        "Px0PAtDt9bh4YQ2/u8DNW7eYmHHwCpLqL09QSoMA17ZoNoPxIdKUhElExnbZePMypaki+VKO+MIApSAZDDDjEOfe"
        "Dt9Wfzo5RGlFEPXphyGWlLy6uEhpcppcsUSr08OxJa4tOarV8XYb40XSC3zu7vxAux/huXnWzl3BNAyCKOHqx5/z"
        "zqUKn763xoef3aZ6WBsTEsZsPjwkJy0m84Jdb5vjbg1Mi7eWUlYXsnjlaTZWJFkH7uyNA4lSNqvHLJfLiEig5APQ"
        "GkMYXFuB5UUXO1fk6qqFGhgjISPLimkIvXLK5ZWyy3J5kvyERcYzqf3VwzQktm0jSdg6aPP1g/pQfyOza6A0R90Y"
        "pcHFp5LNkfFcXM9EK8VA9znyI3pxMn4KA+LQT3U7UEhTUZx2qFh5JmcFhhCYhuC3Xxu0omi8Avm8hpXPvYbt2Ny/"
        "v8UgPaB+9JQkVSghGCBo90K00i8VCdJxkIUCievh2zmOpUtsQEEoSjrlVGWGMFH8vl8dH6K1RmaynFm/SO7MHObk"
        "FGkYsUSf68pnae11bm9t89VmVZ/04PXCVIkbl1a5+ccee3fqLHhFjP1DIi+Lsb6OlpBqRaoVSo8hlw2UpMXlymm+"
        "ufeQ6GkTEk2UpMSWRM/P03cUHRXQeNKi0+md+PnVH509y5zr4gjBl48fs93tIgRoDUIItNaseB4b5TJaa/4MAr5r"
        "Nk92T0whaMYxPzcadNMUQDxXRP/baSaJ/v6ZYyKlTp7ChhB005S7vj908UEci4M4ftFPBoB/ABv2ftrbMXdrAAAA"
        "AElFTkSuQmCC"
    ),
    "p_run_side_1": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADTUlEQVR42qWWS29bRRiGn7mcYx9f4kvctCQpSRUh"
        "EUSoiqBC3SClEohfwQ9hA/wBJNQFK1iyQQoLEEjddEMrJEIbqJpLkzZtrlRJ7Dg+xz6XmWET2CVO4lnOjN5H77yf"
        "vvkE/Zfrcy4Y9MKNiaorFTz8wAcHDocQgjTJSOOUxa0jWlF6qo7u5+LdazVuvXmJXL2MPJaSShIdRnSaHb6cW/rP"
        "rTivE/daKcfsRJ3xiTL1Wp4sc5SqBYJygM0MzjkyYzFOsLC2z3e/Lp2oJ0+iB/kct2amKXoB3TAFazFJRtZLEEKg"
        "lML3NMMFTaBPf/UTIeXSELMf3oaswM5GGy+nibsJh3sdlJJoT6K0pLl3RLsZcqFMHI4wCrnxzgyTE+PML/xBqaIJ"
        "iprlh1u44yLwgHYzvhhEIHDOUqvWyOdylPJVapUCpYpPGob/R61x+J69IEQIfJ2jl/Yo5It8fHuWynCDoWqNcsEj"
        "NZawl+JFh8zdn+eHhWfnh0Rxh8UX8xx1Y/J+gasjU0ghiJOUz775hevXhvnkvQnu/PiQP1fXLuakF/dYerlCkhgq"
        "xSEuVcboxSFdY/j5/gIineKjmcv89vg5q7u7p0LUCfufg6PbTfASH88IWtk2zzeWebGxyM0px+zNaabf/oBhvUjB"
        "a/P3Rhvgi/M4EZlxbuWfCGEUqTOMa0dQVPg5RdQ2rD1dJzq6y/7uIXF0weDDxIowsS7vh1hpKeIhVR7Pl3Tajtb+"
        "Ok+ePKUcBEQdwyC9S7zcS9xBO8ONWa7XG1zJB1ydFEghkVJw99EGB3F8arPtB0HXGqAF680WQ686aCVJMos4luzE"
        "KZmzAzlxldFR/FKRzd8fYOwB2/tt0iRDK4mSCs9X5LQcCEJQrTL5+jifVgRjoyPUR4aRb81w79Eic/ce0Hu2ShyG"
        "g0GU51MsFnlD1blyeYShRoOtxGJ6hqwLUWJJDINBpFZI7RFbi5WCJEv4/quvebUfMRpajpK07//dt7q2H//l7NoK"
        "7zcqtDaboBT1VLBjDMvdNrE1YlAI3d0dDrTmEMGBbZFaSzuOieKY2PZ3cSYIgJKSct5HIOhZw7dbm8TWnmkQOStE"
        "ZNa6n3Z2EYB1jtjaM4mfeSQ6Yf46F+Rf1aJ4t3W9jFwAAAAASUVORK5CYII="
    ),
    "p_run_side_2": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADeUlEQVR42t2Vz28bRRTHP7Mzu/Z617GdxE5oCElD"
        "RVBSNYhKBdFKpRxAAqRKReJQCf4Abj3wD3DlxIELF+6AkKoeqgoJBFRIFTmgKmkhxEpccNI4Tlz/XO96d4dDoDe7"
        "ZLkxl5Fmnt73ve985/vg/7LEv4jR/zXHkwL0O+dmWJrNYxfco4NYY0iB1+7Tbfb4/McKh51gZC417GLSsXRaSqay"
        "aaZyKZQtMS2FVBIhBL6t8DKK0/Pj7DQ8NqvNoZUawzpISYOrp5+i5Fp0/ZBatUG73SeMNV5/gFaSVM7h2rsrXD4/"
        "P5LWYSCMZcd47dLrEGbY/aNJKm0S9Hya+y2kMlDSwDAEu9UGB/utkZwPpcsyLZ6ZmWFjawvfDxj4GmHExJHGaw8Q"
        "hiCONWE7wO+FyUAAOt0uL55ZodU5ydc3bjBeSuGMKcp36sSxBgG2ZXJ46CUHUVLRH/ikLZsLL71MfjJHNu8SnImI"
        "YxhEETLok1rb5Fb59vFBYh3j+T16/T6mUpxaWCA/UcTN5Wm0u6QshW0patVdnMpBsk66Xou7mz/Q7Pk4dpaVZ88j"
        "DQPPH3Dxg8948+wsH15Z4b2Pv6O8V00I0g9Y/X0PV5lMZAUVZ4P9ThWkySvPhSyfzOAUilxYUmRS8MuDJCB+yGp5"
        "n8VCAeELYnUftMYQBpeWYHHBxnJzXFw2iSNjJMhIW5GG0EvTNnMFm8XCBNlxk7QjqW53kYbCsiwUA9YfNrl+f3do"
        "vpHqimJNrRMQa7BpMZtxSTs2tiPRcUyke9RaPt1gkFzCgNhrhbrpxSipyZVSzJpZJqcNDHFU9OqdOg3PT2aQ/3hY"
        "Zn4B07JY3/iVaPCQ3b0G7f4AU0pMUxFFMU5KJe/k1ESOmbkTGI7LT/UDuhmLujI5MZen2e5QOXiEEYToKEoEop+f"
        "nuSjt1+lNF2kY7t4Ty8wiGIMKbn2/lvcvL3Kp1/dpH/vLkEvoa1orfHCkMiQaN+n8+33FFyLvGtx/ZMKmzt1xip/"
        "cvXcMoedLl+srutjqcsATKDT7rFz+Ih2ENHd3sYp2ISuxc9bZcIApjzNC5Pj/JZg/OrLxSJFy0IIwa16nQf9PkII"
        "tNaP97OFAm+USphCcK/V4sudnWP9E7HW6Wj1t0S7R48qtNaPaTzaNFIIvqnVqAcJZnzZ857oClprtNastVq0wtFD"
        "6y/eRIDreXbLqwAAAABJRU5ErkJggg=="
    ),
    "p_run_side_3": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADUklEQVR42qWWy24cRRSGv6qu7umenvv4gi/BDgYJ"
        "I0xAiiJgg+RIIJ6CB2EDPEAkJBbsssoOyWwQkbLJhkRImMQKiu3Yju2YOI5le8bj6Z7pS3WxMLCzZ+w5y6q/zqe/"
        "TtWpEvQO02NeMKjgw6myKXg2jpc7FQsQQpBECXGUsPzyhGaYnJtH9XJx/WqNT94dxq0XEYAxIC1J2AoJGm2+W1j5"
        "z624qBMzVsgxP1VjcqpIreqSpoZCJY9X9MhSjTGGVGdoI1jaOOT23ZUz88mz6J6b49O5WXzboxMkkGXoOCXtxggh"
        "sCwLx1bU8wpPnb/rZ0KKhRLzn92ENM+rnRZ2ThF1Yo4P2liWRNkSS0kaBye0GgGXqonBEIQBH30wx/TUJItLf1Ao"
        "KzxfsfroJcacamyg1YguBxEIjMmoVqq4uRwFt0K1nKdQdkiC4P9SKwyOnV0SIgSOytFNuuRdny9uzlOuD1GqVCnm"
        "bRKdEXQT7PCYhQeL/LT0/OKQMGqzvL3ISSfCdfJcGZlBCkEUJ3z9469cu1rny+tT/PDzI/5c37ick27UZeXFM+JY"
        "U/ZLDJcn6EYBHa355cESIpnh87lRfvtrk/W9vXMh1hnj34Ch04mxYwdbC5rpLps7q2zvLHNjxjB/Y5bZ9z+mrpbJ"
        "2y2e7LQAvr2IE5FqY569DhHaIjGaSWXwfAsnZxG2NBtrW4Qn9zjcOyYKL1n4IM5EEGfGdQIymeFjIy0X25G0W4bm"
        "4RZPn65R9DzCtmaQ3iVeHMTmqJViJjKu1YZ4w/W4Mi2QQiKl4N7jHY6i6Nxm2wuCqg6BEmw1mpT22yhLEqcZ4t+U"
        "7SghNdlATkx5fByn4PP37w/R2RG7hy2SOEVZEkta2I5FTsmBIHiVCtNvTvJVWTAxPkJtpI58b477j5dZuP+Q7vN1"
        "oiAYDGLZDr7v87asMTY6QmloiN04Q3c1aQfCOCPWDAaRSiFthyQ0GCmJ05g7t75n/yhkLDCcxEnP97vn6dp9smSS"
        "tRXeKbnsbe/j5Vzesjyaostq55A402JQCJ3XrziyLFaKJYbdY6pOjqLrILUmzlL6CdmHRrS1FnebDfZNxmjRx1UK"
        "JSX9hqL/EJtBYA5OLx6tNO3rt9O36Jw/WF/r/wFvnGq/UwNxWQAAAABJRU5ErkJggg=="
    ),
    "p_run_up_0": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAAC40lEQVR42t2Wz24bVRjFf98de/wnduw2qey0yIAi"
        "VYhW6gbxAOxAYgMbnoAnYMkj8AqIp+ge1BULVqUkzaJJKrVR49iO7Rl77syd+7GYkDQSjmOzY3ZX8+mc+c4952jg"
        "//LILWb0v2IsG9BvPrvPp7021XYDIwWjMcJ8mhCPZ/zy7JhhlN6IVVr0otOqaKNSotdt0tvZpLxRRURAFTEGWyuR"
        "1Es83GlyMppzfDZbeRPd7Wzww1cP0XqNci3E5/5qWkEEFEHiGb+/7PPzr0cL8cwidq8Qpzm5KiIFqBHBiFycC7x5"
        "mmOdv1HzhXJ5rzjrMdZRLgeYwKB65YE897gsx6WePNP1SFzqOX2TsGEd3mW07rURQFGMMdjJjMkwYtrPGA/T9UgK"
        "F0E8cXhnCYIpIAVJIETnKednKcYLxsh6JCggQjJz5JlSrRf+/cfC8cQRTxyNWmlp0ErLchgEgir0T+w1S6pCUJal"
        "Sb0FSSGDql7Lva5YGTeS5F7xCuY9y14SqaIKuSq6ZJ9FOZG300T+eHfKPHdUguACVC8JjAiVUsCLwZDzbLZerQAc"
        "jRJqwQzfVJrl8jWC2DmiNOP1KCHO3PpyvR6mBJyTuIQn3e7lhZcCwziKORgMOBw4EqdrtbCWm5vUeh/x4MF97oRQ"
        "efGsIBGDOEva3cX2HnN8eER0dsbs+HAh3r9u8uiDLtXNTRo72yR3tkgF0sb2xWcZcBaa22hzi086Mf10zt6KcumP"
        "333Nx3dbHDz/k6cVw77UCD//Ev9eSEU95Bnff9jmr2zI3vMV78TlOc57pFLB7h+QDiJ27tURvRJ5MnOMooyfshHW"
        "2tXddTqeInnO20mMPXlHeDpkQ1vMXU6mnnZYxk1T4rFlL5lg1a938XKhzBdbW+zW6xjgt9GI/Sji206H0BQRe9rv"
        "M3FurZxcKvMqjvXNfI4R4cRaAhFaYUg1CG79t7K0Qo+S5Nq5YgyNMKQeBEUjy/L2+hvrnWWNcUWtKgAAAABJRU5E"
        "rkJggg=="
    ),
    "p_run_up_1": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADIElEQVR42q2WzW8bVRTFf/e9mXHGju0krZMqUJqA"
        "VIi66QIBQkgVexYs2fDPsOg/A4gdYs+qsCtFVM0ihDQmSf1tz4xnxvMuC8clKLHzUd5qdOfNOe+c+/FGuHzpJe+F"
        "N93w8F5dl8OAUjn4l1Igzybkac4fh0N6cb4Qx7tMxYfbq3y6s06wWsWcQhlriPsxo+6Ib354fob6ekp0q1Hmq0/u"
        "staoUquFUxSZwQnqHEXhaB0P+O3PLt//ejgXb64SI8LmaogNfTzf4gqHyBRDVRHPYqxhvV6iGi42xFuU7dw55Eza"
        "VfWcEROnFE5vRpJnjlYzpZwqRZ5TqVWmZiiIEdI4JRokRO2MQTe/GYkrlHFSoP0UIxCUSqckirGGcZQx7I1JI0ee"
        "OW5cXdYKw/6ENHFYO7MMrIVBL6dzklJZ8jBGeJMSRmSqqvsqPRMT8swhRi5v1ctIZol2TokGk3PkIuCuwOItUuBb"
        "Q14oimKsXHgI3xisLLbLzOMIrLDb7ZMUE6zIf8p39mxE2O+PGE7ShSNqHgl73UR2uwOivAAx6Cn4awsVFGF/MKI1"
        "Tm4+IAX0g9se91ZCdtY3XjepbwyHgwF7nQ7PjnJGE0UXYM3NSVCpqCyVKTZWiJZ9/o560zYRwVNH1wtJN+9jizZ+"
        "kpL1OtdOvOL53Np5QLD5Nqlx7P783VSbMZAmyHsPMQ8+Y6W2i7w8IOt15k7ii4L6+OsvaVSXOTo65pfKBgemhD/q"
        "TYtVBNQhwRIsVXg0bLJRsrx1Z53H3/7Is7+a53AvVPJO4xbba3VK/Q5PB32KTKiGAQ5QB0YseZSQd4fcqcO79Qrv"
        "b9/Fs+bqdvnW4FtLEIaMnzwlfXlCY2sFoyAIzignvZR2Z4z3xUcESyV8zyBzcn9h9OP722pQojjhdi6UFWqhz/Mo"
        "opmmPFpbRQslyRxNz+ECSyUss/+qzUGrK1dS8uTF3myq8/naGuthCLkjisccxTHDICQwghV4cdxhWBQLDz2vumZ3"
        "lTbCkK1aDSPC70kMccxP7Rbu//xb2alWNbQWAVpZxn4cC9dcV/lAr7n/3PoHrM5mq9zl6aoAAAAASUVORK5CYII="
    ),
    "p_run_up_2": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAAC7ElEQVR42t2VPW/bVhSGn3P5IdGyZKtxYEUp1I8A"
        "aWG0CAp07dKxW7tk6c/Ir+jcpUPQX9Cpf6BFhiJDgHbw0CKBraBNlFiWaZmkSOryng5S7BiFrEjZyo3g4fvwPfe8"
        "h/B/ueQNavRtNZYV6Defd9nrbVPf3sTIjGiMMDnLSU8zfnzQZ5SUV2r5ix7sbtV0s+bT6zTp3WgRNOqICKgixlBE"
        "PvmGz+0bTZ6fTOgPs5Wd6K3dBve+uo1uRARRiKvcRbWCCCiCpBkP/zzi/i+HC/XMIrpTSMuKShWRmagRwYjM72d6"
        "k7KisO7Kni9sl3OKLRymsASBh/EMqhczUFUOO62wpaOa6noQWzpe/pPTKCzOTtm6vo0AimKMoRhnjEcJZ0dTTkfl"
        "epDZFEE6tjhb4HlngMwgnpDEJfGwxDjBGFkPggIi5Jmlmir1jdn8vhrhdGxJx5bNyF8aNH9ZDj1PUIWj58WlkVQF"
        "L5ClSX0DyKwNqnop97riyrgSUjnFKZjXRvYcpIoqVKroEj+LciLPznJ59OIlk8pS87y5qJ4DjAg132P/eEQ8zdZb"
        "KwCHJzmRl+GaSjMILgFSa0nKKU9PctKpXb9dT0clHjG5zbnT6ZwfuO8ZTpOUv46POTi25FbX2sIaNFtEvfe5ebNL"
        "O4Ta/oMZRAxiC8rOLYreJ/QPDkmGQ7L+wUK9hU4iz/BZ9zqT9jVKA+XmzvyzDNgCmjvQvMZHuwk2EDIK/ug/W83J"
        "x50dvv/6S+7ndfapUzMG91pIRR1GHXfLF3y41WDv0z3ufvcDvx/8/R/dRU4kznK99/Ov2LCFX9vgne0A8+pdgXFm"
        "OUmn6J13Ua9Fae3qBz8YJzIYJ/pBmNCJ6jTLiIlzFM6xFQSUSYkX5wx7TcIoxBscUVVuvd/vF+0270URAvwWxzzO"
        "Mr7tdgmNQYGfBgPGFy5kjbUCjSCgXathgMjzAHgYx5j58VSzgMpb7C6IfJ9WGGJECOeQJ1mGW2F9/Qsi91eEmELV"
        "NAAAAABJRU5ErkJggg=="
    ),
    "p_run_up_3": (
        "iVBORw0KGgoAAAANSUhEUgAAABkAAAAZCAYAAADE6YVjAAADNElEQVR42qWWy27kRBSGv1Nut93tTKdzDxmSMOEW"
        "ENKwZDNIrOApYMfL8BK8AGKDhIRYjcRuIiSkiAVB0WSSnqSTvsRup9u3OizSGSVKJ2M6R7Itu6r013/+c36XcH/o"
        "W8aFElG5a2C16evWUoDru1RcB1VFRFBVsmFKd5CyexjyEBANvArfPtvEawbUAh+1FkTI8oKsN+CXnSN2D0Mtw2bS"
        "BP3u2SZbaw2WVmYRATEGVEHGD4VeP+bsNOLH5y/pDNJ7UzeRyVzgstjwqLgOoopyCaRjIOMYHtWquE2/lCpm0sfc"
        "KoUda3BFT2/WgEXJrE6vyXknpVsdMpNbgkYd13fRMai1lqgbEfUSwk5Cket0IOnIcjHIUcfiVCog8kZ4WyiD/og4"
        "zEiGxS2GpUGMIxS55bSVAUJ9NMIWIALWKqevR6hVnIo8qIRBwRghDnOSC/tmxzq+CUI5Re4A0fElAqOLArS4UfRy"
        "RUAfwKQiQkWElEs2tzahihHBNQYpUcMTQc5GQ1QsizUfO07TlaUAOMYQJim9ZITryFs9bFKfyFEcczSIQcytPtFL"
        "RPppyl4/5DROp7IVBHTeM3yy4vLBwiJLQUBmLUaErCj4u33Mfjfl335eyoknpsudW0BmfEZr83SSkCyKKMRgVMkR"
        "LpafYN0hVROSds+m0kQb6xs03lnDbGzRevErreMDqHpQFOB6OE+/xo9iFk5anP75QvPh8F5G1wf0q88+4vtvvuTg"
        "VYtDdfkjWMG5CNE8Bbl0YiNCMtPk42zA02GXx++usfuqxQ8//3Yn0A0mXtXl8ycbOOd9kvMhWes1vu9iHAc79i6j"
        "EB+3makpm0GV7fVVzqJB+XQZEdyKwav5yNEZ4e87rDx+xGzdxSBYlNwqh/s9sk/fo/rFNlXHwTGmfHV9uLasK7MN"
        "ojjGyy2ruaHuOSQoz7tdtoOADb9GNMyIHOi5MFOvkxQFO3svy/20/mm1Za/VVgWWq1XW55oko5woL+jEQxLHxa94"
        "BJ7DSTTgr+NzpMRpozLBtwSgnab8dNLW6x077/u835wF4CDNbsyfzoWvpdOOX/bjWDtpCkCYZaWPRML/C51m/X+I"
        "aIGcHFgKdgAAAABJRU5ErkJggg=="
    ),
    "s_log": (
        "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"
    ),
    "s_mound": (
        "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"
        "TkSuQmCC"
    ),
    "s_pebble0": (
        "iVBORw0KGgoAAAANSUhEUgAAAAYAAAAGCAYAAADgzO9IAAAAoUlEQVR42gGWAGn/AQAAAAB+Y1CPFQ8IbwMB/wDq"
        "8PeRgJ2ycQGDaVN0JyEeix8XEf0FBQQA4+ntA87Y3nUEFhIQixsZFv8jHRgDCgoIAAAEB//i5+2LAvsB//kBBgQB"
        "/gcMAPP6AgDy9v0A/wEEAAT7BAIH9f/+AOz2+gDx7/X97PP4A/H5/HUE6enrWPz5+ajWA9/3/vwBCO/y85CClqSM"
        "2IZFWa2mLLsAAAAASUVORK5CYII="
    ),
    "s_pebble1": (
        "iVBORw0KGgoAAAANSUhEUgAAABIAAAAOCAYAAAAi2ky3AAADQklEQVR42nWMTWgcZRyHf/9535nZ2dnZbDa72axp"
        "G5s09RC79iAexBoMKgs99NKFlkh7Kh5swBCLgsJ0S6EqPYgLCyoetCKoqFC1SlHCUr21WIrYEqtoExDWpNmv2d2Z"
        "eT88iHipz+m5PA/wH+T7xxMAcOb5xbdfWzmmzp5cDN548YQ6/dzRlwFgebni4H9g/0qlUmH1+odxrXri9bnZqaVs"
        "2pOTYzk7n8uolMuf3DdTuPtq7bMffN/njUZD3XPk+75Rr9f1ueUjZx8u7X1pemqX2lnIs8JoFsVizhjJuIKRPvjg"
        "9MT66fNvXbvXzACAubmfCYBmOj7pWqbIeQ5lHAuezZCyCZl0ghUnRofFXPrdF44tPFOtVoVfqVi+/08PAGypXLZP"
        "nbsYnzq68ObuHdlH8pmUkXEdRkrCNk0YDAjjgISImcm4NMk49NBs8fqZDy7ebDSgfd83Go2GJhCwsviUOz2R+/qB"
        "Pfc9tmsyrwpjOUbaACcTQxmhM2yj0+0hCCK9tR3QnfUmWnd7B2/+sfHThW+v3fm4UmF86XA5n01578zsvv/Azh3j"
        "IpdNcdPmkDFBCI1Or4t20IGSEq6TIGbYGspQSav9VaSMXxbnowUAf3LbNPeOuN4hxnmUdBwrFgJxHIMUhxIGgn4E"
        "oQDTNEGKIAZ90nHIZByG41lv1nb3f3Fl+695nuBuSyollBJGu9eFoUMQGIgsQHOEkQBME0oTwl4fW80mWq0ugu7A"
        "Jp4QM1N79lupzHUuKdyXTo1ROBhiY2MdpAVMbkMoA4wlIaQAEIGgoIWEUBK2bSKtoHnC5eGwh257q8AV6JV0bpS1"
        "Opty0NyEjIewuAmlNIhsEBHAJBgZSCQcpJJp6eW82NOwtjthf+23379fW/v1WVpdXU3cuvL5d55Djw67HQEZclIx"
        "OGlAayitYZgcMCzEimkz6RFZDtqhQBSzwyv++U+JCOTPz/Mb1na2/PiBy5OFfMmxmJLRgEHGYEQwOIMmjlBIMRSa"
        "37h1+9JmO3ivFYr+hY8uf7m0VLZrtW9CPjc+rqufNJqlUulpRfzH7IhbDLodTUoSZwxEBoi41ATWGQyv9oLwSO39"
        "S10AWPV9/kS1GgLA3xqFdY62IVrdAAAAAElFTkSuQmCC"
    ),
    "s_pebble2": (
        "iVBORw0KGgoAAAANSUhEUgAAAAoAAAAICAYAAADA+m62AAABQklEQVR42m3BMUgCUQAG4P/dnV5eanWkoGVpRENI"
        "o1GLSxAENTS1VRASiLaJQ3BFQ0NLIQQGzg5BS1MttURDoE2FZTQYDYekXZ7end57LY19H/CHMRAA2M8kFw+y6ae1"
        "hfkgACjxuAAABABRlDgP+DncqhSx6eMBSUrWv76fm222clooVBVFEQj+kVhfTczNRPO6Yb2WH0tLhfPrKjnMbk4Q"
        "w7pgpm4LzOBNXRfCo0FteCQ8S8R+rvJeq6laZ1nwDQbe/F4H3FwPLp4C1ABsgHM5YVHWm4qMhTovH0XuU1UvGz8d"
        "dAVX1+GRmdPro+KQn3J9XtqhPOrN1lVknI/xN/elYnQyFJBlOeYQJbtt2Hy7x4jJeKvebDnvHsrbmaNihZykUuJO"
        "LmfupTfyHre0ZRqGbds2nKIoNDTtzKJk19Poab/wzYb4OKayYQAAAABJRU5ErkJggg=="
    ),
    "s_pebble3": (
        "iVBORw0KGgoAAAANSUhEUgAAAAgAAAAGCAYAAAD+Bd/7AAAAyUlEQVR42mNkQAOTWsry/vz7H9y37bBHsrv7b8aY"
        "GFduVWHhwm8f3zIICPKzqanr1LKyczFcv3Nv6+Edp8NYtKUVj2gpihv8+S7BICjIzfDvH8P//8x//ulrqnn/+sN4"
        "lImXiyXj16+fVwQF+b7x8/D85OJg/v/317f/P79/uybIz5/BvO3A6afSgixfpMVFwpiYWP7+Zfj/7/Pnr2yHT5wp"
        "ru1buI2xPjSU7RPDW1FeIe6ZfHw8XiwsrAzv3n/c9vnbn3S+71yvAf/jULkGw7nzAAAAAElFTkSuQmCC"
    ),
    "s_pebble4": (
        "iVBORw0KGgoAAAANSUhEUgAAAAwAAAAICAYAAADN5B7xAAABdUlEQVR42lXKP0gbURwH8O/vvXf34l3+XSO5VmkF"
        "SYpeoeCQVehSQsEMpQ8cHMwSKBiKi4Oji06FkEFxcQiCUCgZOkkpaqWLFDqUgGOXlihiJZq75C73XNvP/OH4H9Vq"
        "NcPzss5i5c2nly/mE5+PT78DgFKKdzodzf/dSimz1WqFpdni8tyzwkoubb0qPX3YzY/b+qB9+FspxYXWmohIA4Dn"
        "eREAUHDta/9CP5qaGozNPN4hEXUtHrwmxzkTRKTL5YIEgMujD0a5UAhdx5YpMyaTB4abt3umfOL2bv+WNrZ3v9Hm"
        "+tvag5zzPhFr0oHPoX0kkwZ382khJUOkYwxHCC+ugvDPpb8qRkRL6UzGzsoxpAwG6ACEIaADDMMhmOBgxJhpCCsG"
        "lviXr2d7k266OJF3nyctOxqMYgbGwDgDMQNMJKK+H4ofP8/317ZaC6JRr8t3zWa1OF2074JBxe/3Io5YMBqBEEdW"
        "QrKb3l3748mvaqPRkPc/xoP/mO5LfAAAAABJRU5ErkJggg=="
    ),
    "s_stones": (
        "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"
        "TkSuQmCC"
    ),
    "sand_blob": (
        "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"
        "9Urv/2X8D0rP2dzT34LgAAAAAElFTkSuQmCC"
    ),
    "sand_notch": (
        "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"
    ),
    "ui_hotbar": (
        "iVBORw0KGgoAAAANSUhEUgAAAQAAAAA1CAYAAACusjXMAAAqqUlEQVR42u2dWY8kSXKYP3P3ODKzqrq7+pjp2d1Z"
        "7lCzs9yDhLi8RPGQRJGASELvBCQCEvQT+Af0A/Qi6FGCfoAeJEDEPggEdIIgheUul+RC3JnlzM7Rx/RZVXlERoQf"
        "evCIyMiszMjqquFyd9kBZFtFR4Qf5ubmZubmZvJbNxm6Ai+vl9fL64f9kl0PzNDkfzCDGwewnMEkhyQBrcEGqB04"
        "D2Ig0+BKUAEkQJDz0NXb/7+FoxxEAx48YFSE+Pj/3gJq9b5i/fvFbP3/N58bNVy/lvV7/OreE+sf+r5tryK2V8Ui"
        "kBDv9/W/Lb/f7s3+DvUft2p3i7cW7vseBUqG29d/v+1XCzfx1dbTry+44fI3n+8ax1346dd/Gbj5/bby+v3dxEei"
        "tn/fwk36aYml7Qd7xnkTD+fml4DRkHgIHpQHC0xrOBgRdjGBXQwg/N6//heUp48ppk+o52dcO8hIxKMVhBBwLuBD"
        "QCmDUgqJ0wQVwAvnoEa2/n8LJXhssBhRBCXgPEEJRhQ2eMSHc+UEJavvvXQTMIiswTiBbfd8G0y0XruXELp7FwJa"
        "ZOB7QfmUoBQqgA0ejXTtc4Sd/Y4woKjwsqpns77g3Fp/Np8b0V09m3DXOPTxh3d42T1+idJr5bXj0dYTGdD29gUR"
        "gnMXxv+2cvB+4LkQao0X2YPn3fjXUjfjsL19Lf1oEVw4/16izBo+NvFkRK39fzsO4gMOQZzGsT4uffpJlB5sv7UW"
        "LQFxFcE5TKIQk1GQcWoN//E//OFWJrCNAYRf+vU3WJ58xOLkIZ++c5305hG+WqKDQ5pJHruuOnbmg21QsUPUMGZQ"
        "RinLJWVVkCQJxhhKV6JFkyQJVVU1rBFEpBNqRCR2KSiyUdaUpBDxaxA8y6XdMbQRJkkGeELTn9Bn03i0Tga+DwRv"
        "UUoTQhyMEAJaawCcc93fuzQtpUNXnnTLgkcasaiu/TrLaf4/QppvBmoIq+ctDjtcAs5ZkN3jp5RfK6P/N0HhvW/K"
        "1Fv7oZQZxD+E3vturRzwODeEH7DKDUm6e66A0v5c+f16nBOUWvXPewghtlMphXNuN34AY4QQAiEERIQW9d7HvqWJ"
        "wfv2OSilunJCCHhfDbZfUotJFMoHyrLGe086Mdy9fohMbvGNnz/gW388O8cENmdl+O1/+ia3boy5/+63+K1f/1Ve"
        "uXONP//mH3Pr1gRxFnxAo2PHgyEEjXcQ0HSz9IUvT34rZbFYkOc5SZIwn89JkoQ8z1ksFueItk+8AOWyXiPATQIy"
        "19JBArTWn5v4IbhzE27r92JR2qG14L2nqiq89xhjEBGstSRJMtB/RfAGgto5gfZNAO/9OZz071cTVLY89wTcsBIp"
        "spPAQwgIuuvLeQa1B39N/7Yxvra/7fhsxY9YkHpwARq+VvjfxgBEAt6D1oKIJgTXMYBWAm6Z/i4GoLXG+8hElVIo"
        "pRpJ2mHdkvEkwXvbjaNSCpFIT+3YDc0fbUArHyVpm2JMyuToBtn12zC6zt//6lt89PBPePr+ujrQZwDhX/7OFynm"
        "p7x245gv/dhPsDj7mD96++vc/+h7ZKnBW0fwggoGo1KEBO8E7+MKP6zjur06+HQ+ZTKaYFLDfDrHpIbJaMJ0PkWL"
        "JkhAGoWoD+OclZ5uKGsw2iDsYP15mm3oaGEr3P69J0sFZQTvHMuyJHiPSRIEqK0lS9MO8+ehwlVCEIVCGp1PtrZn"
        "1/N+/7b1Pzh/7rv+c0Xo8LsPenx3v7Ix6I3y5IXGv23f+XbJBZ57tHIE8Tvwuw9G/KP0Ofy19bvaIlphlMYFj7cO"
        "T0CLQhm9YSsIW8fNBQ8+IFqhRUW2W1tqVzEZJ1hfE7wHEXQUNwjeY50jTZLd7RePiKeqFzgLea65desWR7Mp1b37"
        "nCwsv/k7v8v1O3f5g//zTf7vH9zrmIA0uwDhN37hkFdvCG+++ePoVLh79zbvfvBd7t37gGcnNdevGwiaEDTBG7xr"
        "uaYhUIOagVSXHABIjOkIqk9gCkWQQGrSLYTXEGQI2LomoAaMWDJIgIk2eAL40A1gSwAowVb1wPcK8YYgMmAkjIQT"
        "nMcF3xgHI0GJFrTyeFxHQMH5rh19gtrJQNUwfo3WiFIoEZz3eOfwIWC0RhtDVZZrE73Fbx/PO2FT/hD+tSisd12/"
        "FIJo1eF3H4M2Sg/iH6cbW4Pv8IwStChEK/I068a3Pw5xvD1a+TiRLlU/pImmrCqUCFmeo0RYliXOWhA5Nx6E0IMK"
        "8ele+tldf6D2Nd5bRAVMs77no4xXX7nLndc+Q1AZBzfu8s6Hz/nPX/vvvP31KUQbPuGf/7N/TD77Dq/dUHzmzhHP"
        "p2ecPnvMYjpDmxE37xxw/9HzKGqFNBI8BkFH0U88znlQ4dJW2MlId4RvPZ3RqDX+ZEk1yGF9HQjiBghQ9liBbUcw"
        "KOkIxdvQGH8YlADES0PW2ydgO0EJccVRIohXkdO7gLMlQXw3ISLDWjGgsij3W+nVkITluwnngsfVEc8SHKiK1MgG"
        "XtkqgUjYDo2sJtC28VnfjWiNtC1D2E8fWvweBrzCa0BHZHhBSTSRn5UVkadLMy4CYroVtC7mDUO7TP0wyjTL2uPq"
        "gCpm4ONOmQJ0EhegnfglgHMXop9dz71WoFKMaLQSCDXOawoXqKqKqi5J0jF/76e/RLm0vP3dr8EJwQBMsoTFw2fY"
        "PMEuFzx+cJ/7T59yWliSgzE3777GW3fexKNxkiIYAlEiENFxB8BHHeyyDCA1SUcw/ZW4hS0H3C2Sqz0EpPYwgNBb"
        "kRX4QO0stqqx3nXt28kAcIMrSH9i92FLwK4KkZA3JJa+CDpYf2CviK2M7vAQGa1bw/+2ibvr/vwKlZyTWPqwxW+i"
        "TScyewLeum4lHmZwshf/qNAx8Pb9Ph0NMRBfs4b/F63fKN1JOKiVJKJFkWTpmmR5Hp9x724f/eyq36nIIYJRaAFb"
        "LZidPqeYPefhszPms4LPfPrTfPTed3nn7e/xc7/8T/hXv6v59//2v0YbQFUscHaJ854k1QQlTGeW7PCI4zuv89m/"
        "80VOphUOjQsKH6Le793K2DFKkyt5KlRVFa2jRjCNAaT99Y1YbX3njSzJXiPWvuf9+kII6BA6w83w974xRLlmGfZb"
        "oajQSUwEhQ8W7yILT9OMEKRn9fVR/2v6mR/le6z8w0a8uq4741P76xubrLVbdw028bx7l8CsWa03/47vrOpucd7W"
        "v1wur0A9K/wLusOzDxZbe4KvSZMcxDcGa9fQrsV7IQQYHR0OGrH34aGuSxKtMcagte7GsO335vdr+BUfHTl20M0+"
        "6AXOijlaadIsIxkdIDrDOcf0yUc8f/iUT925TTE9pbQJR0cHPPjwg5URcDLKkFGGTjTpeMLo4BgzmnL3M5/n4Pg1"
        "jm+9gclLnBh8Y0CU0Fhlm/3/NNNXsMLCcrlcI4j+ROxvqe0iTGPSKzGA1trat7oqpdBadwQ76GgV1JoV/JynQGM9"
        "DkEaay94b5tJ79Cm0w63WpPzPN/Tfrt/mvjVVp6IdH3r42bIkj2M3+3j08I+A++PaZqmpGl6RQYQ8e9ctM63+Pbe"
        "Yq3HuZosG63t6mzCLE8GHV/3WeKtrdaYW39R2Ua/638rCHqQfoZgEM9xFT3xlNFo5fDVLa5PMh5Q8az8Hmcnz7l7"
        "+zYfP5mDBJJmWz7+6x1KaxZVzaKqKK1nunDo9BqLUnjyrKD2UUdXSlDak0hAi0dpjwiUZXElTyylougmrdXX+06k"
        "csGvqQjbRFLnriJCRhF70/jWtwkMGmEQJJhGh3ONbrYOjQbrHN45XNxDAhGMVog2lOUieuQ1xrHWeKVbG0BZDoqg"
        "+0To1CSd9doFf05E7u+CvIjxcUgF29yFae+td51Kk5YJOjGXppsW/1pSqtrhrMWHSOCi4raqKGG5rBrrOoiKthel"
        "k2gjUKGh3zCoIu5TAVzwlEVJ7Wwn+isE6x2JNgP4VYhPBulnEIrHKEXtHEUxx/mKUBfMZnOW0znTU6gWc9Lbr/Do"
        "/oe46Sn/5T/9yYoBzOdzxpMJXmY4UioSSqvJxzdY1Ia6VHil8SiCrbGhpHYlsET5Gk+gcgon6hL8q3X9VYjWpMag"
        "jCHRGsQ0u8uBs+fTNQ+sTU891YhCl/VEzEyCGE1mUrRWiA8sq4qyLKmc3fv9PpgoTe0dwTps8KTakI5yknyESVKs"
        "05GJ+YANFvGh84B0BIJ1F6jH7/W0M0qhk4TUxF2B4BzOOZ6fnW3H6wXHT7ysebD1PSGDEjKTYLKU1CSI8gS/ZL4s"
        "WNRLHIFUmyuPX1GVuKomKGGSj8jGI/IkRSeaZVXiBUId8dnitfXUc1U97Kna83zcVT+6NYoKSZagQoqra+aLkuAW"
        "w/i9Av0iHi2QZglZkqDTFJUpxuqYrHiFUViilfD44we88WOfw1U1v/HbP8l/+/0/iwxAa423UFnLsqopy4plVUYR"
        "MWjQimVVRaeFqqBczqiXp5TLKa5cYL1Dp4fRMHjJq65rkiRhNBoxmUwYj8dkWUaSJCil+PCDB4NiqnNurwg+RMLX"
        "j2+Rj1Lc6IAsT3A2MJ8XzE5nLBYz6trtmQLDIqIxBtdMtlakPzw8xB4eMhqNKKoa5xxVaVmWC4pFSVkV2NJibcVo"
        "NBmsf5+a4pxDJYaD0ZjJ0SGTyYQkSfAenIP3v3dvp857EVVg5eGmEQmNhxydI83Nm7cZjx1qYoBAWTpmpzOm0zll"
        "Wez1FBz2xPSkqYnMuqowxnB4eMi1a9ew4zHGGIqioPYOV9UsyiVlWXbvO+cYpaNLi+Dt2I9GI8bjMQcHB5AanBNO"
        "pwVPnz5jNputbCFhG36H6WfQk1Q8r736CvkoYzweo8RRLk5ZnE558ugpjx9Muf35Vzg5OUHngfRgwle/+tUVAxhl"
        "Ca6OW2VGaa4dHjAZp8zmz1Cja0yONMvTJce3jvniT/8D/vKb3+D0+RMm4xyFxVqL0Xn0Kb+sGcd7rLVkWYa1lnfe"
        "eYc7d+5w/eZ1Pv9TP8WnXv8Uf/VXf8XR0RFlWZLnOUVRrBm0hgZw07V3E1a149Hjh1R1zWeuf4ovfeknKYoZf/6t"
        "vyBJ7nauwt2EC+cJYN8EXC6XjMdjnHNdex8+fMjJ9IzXPv0pvvjFL1JXjne++x2cDYwnObZyeG8bG8fF698cC+dc"
        "J4KfnJ3y8eOH3Lx5ky984Qvcun2b27dvcnJyglKKPM+p68iQhj0YNxiMUl17Wl1c6wSl4PHjpzw9ecqiXPLlL3+R"
        "r9z9FA8++oB79x6QpuYCrsLDUHygrmvSNI0GTa2Yz+fc//ghR0dHvPbaa7z1lS/z8Ycf8f6HH5DneTcGzjmMurwO"
        "roJv3NlL0jTlu++9S2lL8vGIX/qNX2P+/Dnf/va30VqT6MZpKMRzAWuGbtk/R/pGxdbbNE1T3v7ud3h875QvvPl5"
        "fFWRYPBOSNOcbAzKJFy/dZNFrVjMp3zwwbsrFSD4aBxZuZNH32zENb9oYQ0q+ot7FfASRX6CievfFSb/J3v5F4ZB"
        "Ihf1gDSw9YsP4gmiL1DOJ9Nyv7V+rlx/aI9NSK+u1UjvNN71jYYXkwJaQ2PotU9dalxeDO7vPxv9l6bN/or04wV0"
        "OF+f7/3d/RrbD40Ib65IM6Hxw3Cq2c4UhRfp3JpbA+nZbIpJE2zIQCnyUbpiALrRD6/akO/XtU083Vf/0PNwif6F"
        "73OkhBetP3wCdV12R+AydHFV+pEr4TJ8AvR7MQbZfy003oDtTkF4gbMYL4q7PM/RiQEbz6e0qqj5fk/eK3G6LXvM"
        "LWIuskK9vC6mx1/l20+SeXziDPRvsE3n8HEJG8uuuXCRK01TRCtss93Y+n2Y1gAnP2SE+kmuMC/DHnGOsV5eBZAf"
        "uMn/17/6v9gitubjckHc7sLlRds/n887FUBEOtuOAciyjKr8wVYBtumm2wjuB0UE/2FUATYlgKtM5E1C/+unH7mw"
        "BLBt0ly5fpEL92+XBBBekJG8SJuTJMEkCcGtYlSs2QB+2Fb+l9cPlgRwGbvMD4oE8DelZnUGwSuoaBdtf2sDCLVe"
        "c/02QAy48VIFeHn9LWXa308VYHOivajd5bJtnc1mJFmKI++2ejsGECO6DF/ee+q6hiwjhLjnCnm397k/asnw1d/b"
        "XDmVSCfvtn7r7TttfcYYjDFNe4bL34nUJrxYu+9tjMH1wno556JL8IAIftHDRpurat9ffK1vvZU46opXUwF88Gvn"
        "LDbPALTt6R/Y6atY+whv8zBVH+/9fscQWA4ap6jov++vbMQNW0T7XW3a1vaL9G/f/AibYxYC9Oh57ZxLQ3Mq/hG/"
        "30O/m/3p32+GEOv3q38Ow4fob9OqAKoVD15eL6+X14/ulSQJWutzDFG1q+jL6+X18vrbo5K1TMAAVzyK+fJ6eb28"
        "ftAv52IMQ+ekC0zaSQBFUbzE0Mvr5fUjfm2z/ZhOHHhpCn95vbx+ZC9jTHQF9vF0bXewCKKb4Mvr5fXy+tHW/dsI"
        "V22+gY4BmCaeXjh3aiuG/BJiwoEYT7XdMmxPq61XpJrQWC8OY5mXg/Tgi9ffnoJUvZ+E9d+qf6u6topZTbkvAtuc"
        "igrf1N+EDQ8r2I6Jat6LH/fgxk+1qdracQzrP8XqJ92YqwYvLwrZMg7DkJ3PX3z8ujJ7+NikEwlAD58tntvxvgr9"
        "tvVLb+5Ib5ykudfNOLbjuXp+9fnDBvRNrwIxUpO1cXvZtXkamucGoCxr1BoaIhFFRLnmZ5FgIbgmtt36vrVuYvfE"
        "nU15YRh8TWqa4MmuxmhBS8DZmBYseIsEh1aQGtU9D97irUcRQzzvrCeoZmJvh8HVKO/QQaO8ayahQ0IM46VTc26w"
        "esPWIX5woqNj9FzvkaDw3qHQaDEYFQnEEEiVUDuHtxXBeYyWJktN6JhwQ9EbcIMZ9X4h2NgGUSgcOjgMHtMcCE51"
        "ihGDQtBofHCoEGLCj4bp7/5JDMipYsQbEVYprqTJ+NPgUklAN1xVS4iTw8cck3JJ+gFBKY8jxPDZPnT1dLDHEBUe"
        "3SxoIQgSPFqSYfodoB+gCY0X+9PSjvIOgsc4RxI8OggqxPdiGDnfeAIKTfC3wfo1GmkXrCDN4hV/1jYBT4MQfAxB"
        "Hie7RrTBJBkuCKVz1M51C3cjAUQVwDdnlruz/bLiWLLrwHATC26Nebww9GuiykXEmXN/y9XOk8vGCr5rQkPb3xVc"
        "n3X+QrBLxSUts23rH4Z9qes89GuwX6cMQQB/FSOQ6o2F6mD/2X54efoJTQyC9rx9kG2S2R54hXgEK7yfr4+Bej1h"
        "1d4L0O965KBt8RA2cNqjWRua1T8EXBO2rJMAYsHSE4A3JpyoRj2gJ1aoNWbhiJ54qgmEcDmoEBQuxCQbnrZetXbf"
        "h9LwdsHhcZeuvxWbwpogvrr3ISpDaguMElPdDezOoKTK4qljYJU2oQl1F/Qj1hc2YFTEGKjfIyhCc89WGJqfatao"
        "0IOxeI8XjyC4JtBkDE7imuzNYV9cHEJTg4/rW2TtoQn0uoHPNfwKeKmvQDcgsl6+6pXf0tMmHYWunU0/r0A/SvRW"
        "+mStHaCkX2+DrxCaVuyuHxG89FQ11SSdVaET57cxPdWoV95HmvNhfYYbAJMmVHWTYaSd4F0npBfZ5JzGFKOQAEo8"
        "SMA1VP9CEOI55aBAKQIGi+CDxiLQwPa+/xzVKC/irlB/jKQSMLgBCArXrPrrsFlBxDUiXTgHY+oKi1M+ZuJVQgi+"
        "uXcNkRichA5qDE4sGr2j3gYKXWrPtj3boEI1/dFrEBRO+YYZCUY0Vmo8LiadAHyj6G4vX2GDoDC0R0wcHoLGqWgn"
        "2MQnvXuNwknE32Xpx4nBh9gfHzRW1ukl9nN9PAXBS0zN5a5Iv06SrXTT9tM2qpVtxPno2m1wEtU7Tz1cD4qgIn6U"
        "CjF7lnKxH7IZk9Kfs1O1bsdqQ4ldcwSKq/rGaSNpQg2xEvW9SF8bjUYGQszOIs2a8CKwmYQRWYJDmtBG8Ufvby9q"
        "7XmrnUaEXrb+QGhyHuz6ueFwLShcrH8oL4DEtSaKrNKEIfM4IRLujp+IGlaNgmbfcVjfk/B8p/3HH8Tc9V6iT77D"
        "xdVfPK5hLcPxagJI2kQ6b6PbSE8ElkHcxnGsrzB+EvMt9GiDLXjkHF4j3figGpXs8vUL28euX2c8ALCqN57BkS5t"
        "2FD9SjVRfKRJGqqiJd+1Bl/x59Tp7v/Ex1iEWqNozhQ09NT4Aeh1Eb+Z8F5WVt4gjU6xxiCkpyLQSw75glDFpSRA"
        "NECJ4EOcUqExLrb3Pqi15xodwzvLJertQQS8aiSaczB0Ks82ER9xzQoTumyz52GIUosQVwGJ4rGXRhdsYrmFpv+b"
        "MNpafBN/fxtssiezPXdcVNciM/Giuvhxq36Ck2YfSDUJwyV0ORE3cwWux+VvsjSrmHvQS+hSZIkonMgOvLbtaERj"
        "CZemn8iCXZRqiBmaXI9utuE1NB978air0E8Xj2/LuPXoGYmrf/tRzAWpo7S0p35CjMMpARwCIeAaE+imyL9uE1tJ"
        "AGsMuy8BjMdj5mfr1uxzYsCGDcB3+n9DnCEOvGrsSS8GdaebxvTT67r3pu7WtxFIiJNJgsZjL1f/mm68zdYQGhtA"
        "o09twI4Z7k1MIvhAzGLroyEmNCLqSiffZQNgjw3Ar9q1La59L9loK8F1sLNxNGJxr98R320ii+399+jY4mjNwjXW"
        "bN/pvLttOJGWWhsHl6YfaW38TT/UUH2bNgCJaual6SdozA76GbIBuNb2JgJ+uH5RgvNNktv+AgIrqX1z0od2Cz8Q"
        "nEWJblaC0BkjDcCTJ08YXdkXKIZ1vpQtNfSQJTTMhO5+H9Td9+aK9a+Mmi8GI8HFVOk0GYA3oEjcQsU0/x8f+rWU"
        "UAovbgPG6RUNQLvwcLF2qqHnxFTvXoTgdXMvuKZ9vm1v05812Blkm/JC3zgcZbjB9oVWRL7C+DUS2IvQTRTbA/hP"
        "oP4e/fYhvXu1WW+XDOQi9BtVCBcaKblZGjya4PV5hS+sM4M2LPzqMFBPBTg+PqZePuXJkxPGk5z6Yc10WnB6esqd"
        "yXF0oJAQEyw8fcp8dkZmEuplidFtTrYAVwgrIuLJ85THjx9zdHTEcjHD1Ye4usTXJY8e3udwMiK46C/g6pLUqC68"
        "kncM1j98nlsoijl4y2K2ZD49ZbmYMR6PuXV8nXfeeYebN28Ob002+t2QnSBPJ9RlzF+XZTEuvVEZ73/0IZ/59Bs8"
        "efSQLMs4nIx49qxgdraIJzWN2Xse3bnheAhpmuKsY1bMmJ2d4WtLVSw5ffaccZazmM5JVEoIAVu6bmc62LZ8P2hh"
        "MEZBsJ1w2bY2OId1NVmieVYWzGzF9PQ5x9ePGOcpoyzh9PSUyWR0pfGr7JKqqijmU7IsI89zskQzGWU8efSQT7/2"
        "KrOzk6gve0tZzEnTlLquY1Rs7xnyh++fmD0fMSmA8synp9y9e5f59JQ7t445Ozvh0cP7zGYz8tT0xO+wcqJoGGvE"
        "8+4+xkRgkb6cXeUUdDYwrwrqypFlGWdnJ9y6fg3jYq7CxWJBUTiOj49ZViXLIo5jF08j3tjO0aQuK4wSblwbcePo"
        "kCyNwTbyLOHG8TVGn/0svzgew+QAshTqGsoSzBVFiLKEa9dguQRrmYxyrLUcHh6iJmN+5tf+0aYzwPrf+wJKXCDg"
        "xOzDD/noo4+aiSlkxzd46+6rvPWzP3MRFrZnq7xhDnUdf819+fQpDz5+iPeeO7ducnD7Np9qXbNFoA3Xti/givdb"
        "nYG6qyjg8BBEqO7f591336UsS27fusm1u6/xc69/bh2vLxp5Zk/+VPfkCffu3WM2m3Hr1k0ODw84vHObVz//JqQp"
        "VNXVxi/LYoqjtt11jXv2jA8//JBHjx5xMB5x/fo1rt99ldd//I2IC2NgPo+423ckvh2/Tby096MRPH0KaYq3NQcH"
        "B5RlyZ03PsedEHhjX4KVqwTUkcD0/XeZT0+ZT2e4qqAoCqy1JEnCZJKwWCxIspSjowMm1w9Js15y0MViQXH2BO9A"
        "C+joGkexmJEf1SRamC8Knjz6GP2Nr/Pxxx+TZSPyNOky3hiTstUD44JXsVx0sQnTNGU+m1LXNYv5jKpcbg1W2beM"
        "a2X20I8MIvDs7AxrK0IIJEnCB/USc++DuCJau/e8hArDcRWNMSilsDZmUtJNKumyLDk7OyPPMz4ql+j793DOdb7b"
        "21JLb1uB971zdnbGaDQiSRKWyyXT6ZQQAveCZz6dUSyWPSee8w5Zw6nHPGFPerTnz59jrUUpxbKY8eTxw25MlFLI"
        "FVNkXLt+RF3XXUajNoJVURTUVcn07JT3vvsOzjnquibLMrz3lGUZ8Sz6Qs5n26IotTTkvefg4IDp2SlPnzzGWtt4"
        "G4b9GaavMHeQQFmcMp9PsXXNKElI8aRGkSUJlVGUy4KqLildweLkFF/3YgIejCcsT2GUEY0FeDKjkRBIdFwNR3lG"
        "XZe8/967PH/+nCTJuHHtMIqWzjE7OV15H10iz/lolLGIlkhsmnI0zinLGLL89OmjLuf6bo9BNVi/oAfrD6HGaI3S"
        "iuAq5qfxiLTWGq01y9npniVuOD14XTuUioze2gqtE7IsiTswrsZqz7KYdrnqtNZdFBdYxXHfzeCGGUCSJNTFjLo5"
        "+T3JTGRuyzmPHyzwTq12dbbgeZiAQ7ONt5sBTPIcMoO1luXslPnpM5Ik6XI/utaxYMf4eMfg+D1++OFaqLgkScjz"
        "nIPxmOOjCYvFgqcf32exWBBCIE3TLpzcaDTibDrfW7/ETKdb4WwWGazyNbeuHza5ADOqxZSyLC+gwoUrzZ9sFPuS"
        "m4TxKEfXBXPvef78OY/ul7x651pUIpQiz1Mmk8mKASiluHl8Pe4B24rgHJPxiDw1pCr+33KxQCc5tqq5ce0QpQyp"
        "0XhbUy5mZCbjKumdDI7rB6OOodR1SaiXjJKE7GDUxfzbtUKtT5Dz5ccB2F3/eHJACA5rLVVVE0JcrVKjSFNFORyx"
        "beV+G1pCXYd5kiAq4GygtgrvXOeDbpJAWcTkkZlWZONxk7jTU1UVVVWR7TuxuU8DwZGP8i53XlEUnf6bpllDgGon"
        "AxiO+egHzR8AwRZNaGqacyM6JqsQwbnQMx9vHx+/Jz2auECSpaRp2h139d5jl/OYwLauqYuC3GjG4wnGmC6On13O"
        "SZXr6ej+HBStO/09Jj9tLD8NvP7q7SiBFLO4WNVLDg4O0FqRSLI3ZmZNfWl36CCePEsaPMR+q4bJ3b55k5Gq0Dqm"
        "ma+tpyqWzOfzFQOYzk4pTh7z2qsT8sSg8JyePKN0Me33raA4OrpBPjrk+dlZNNIVFT5YgrME79DKNaewokPJC0HA"
        "10ucFZbzM9I8B++5djRBQkAnGly1Na1y66IqarieaIne/byYnqASRZ6kZAd5TA9eV1TFnPnshKPJwe70zASCarZW"
        "pCGcDWhMzJqLVoQ0pc2aq3WCaIXImMraLr003lLVFTiL0ZCosD9VZXMKbls7bblkWi0wotBpQm4SRvkIjeCCoEPA"
        "4eL7aj0dtiOggx9MS24UcRt4R/2L6QxCxijNSMcpidLY4CkXBfNiyeF4srKIiz8HY3rs3fRz7WCEaI1RcdvSB0+N"
        "Q4uAUlw/vsZ0bkiNQScJdVlSBQvOMV8sOJxM9tJPUGGVhr37/1h/qmFZlNiqwunonUKwJKpp/57xQ11i3jTQNTuJ"
        "RkeHMFvVLGZnnJ2d4ZwjTVNmsxmHh4eM81GTFCSsSwBlUSAhx9kqHpkUYTab8eDhPaZFxVf+7lcxiQLnGGcZvrYY"
        "M2J0I0cpqBbTeCJsr8PKNgiJTnAenjx6zGSUsVwUHB2MefzxIypbc/vmrbV99daXPu5PO5Skg/Uo9GD9CqGyNXVZ"
        "UZc1CiE1mtHRISghS9LdjkCs8rTvEtEW8yWiAlolJGmCEhNVDx+DNC7renX8t3EfzlPD+OiQyeEBi9l8tyOONFGE"
        "tzgAtTA9TlgUBeVyidIqrhgiFIsFs/mcV195pXvfh5VD0b5yY8LRxtVpwA/i7u3bzIsFxXxBWSyoAujEMBmPuH7j"
        "WjOe/tL0s1wsCQG8dfgGj3lqyJIUkybgm9OHweNtha1KJpMxRweHzItZ1NUH6tFi8Jynb3zsd1nM8bbiYDxCGY2W"
        "CS54UqOxtmI8Gu0Zv+TS/XcioKM6Zcuas/mcjx8+5MH7b1OcPEE5+MKbR1E6ynL0eMx4NOpJAF7x+ltfRsmUB09O"
        "cQF+4vNvgsl48vQZ7/3ln/Ln3/gmx7cOefJ4yqdff5UnT55R13U0bnVuwJc/UTabwp07BxRFwZ07d3jvvQfcuXPE"
        "yckZh4cTpq2OtmMTIM2uZkTO83xNh2yjp3ZionUDBsBYvrB7lmgVbRBaJZhEEbxQ25KqjKe0vAedqA1DXSTqPFcX"
        "CEvt9hqZJ5MReZ5Hm81sRlV5kkRiqvVlsRWvm0bwy+JXNXvQaZoyaoivKIourXhV1Vcqf1lAmsa+tOpTWZYURU1d"
        "w/HxiOVy2Y3z2VnJeKwZj8ecnEwxyf5NgM0Nkj68dnTIbDbn4OCA5XKJUor5fMnh4ZiyLLsw3DvLv0JunoBQ20A6"
        "GjPJJyQiqFAzSoTP/cQb3H3lmNRo7j16xLf+7Ns8ra/zh1//q4jX34rb2+GXf/UW//Bn3+LRxw+4fnTEKNOkGh7e"
        "v8fpyTNGo6wTWoK03oCq05q0Ykg4ZbmsBp6ft9RvEvy+yMXL5bLRzfQ5H/zoS2321t+f+P3Y6+1OiVIqhlbSq/RK"
        "1lq8902++XCu3vY+8pXd9fdjuPctztvi92+7ptNpp1NbaxGRtft9+N23i7Ave9SmjrtZ1z4dWCkV7T5BMEahlMG5"
        "mhCkYT5q67jS+Lbvo4999ccJ6jvVbLMeY9IV/QfXeD02ZzqIxup216aNutPHbWvYbd/13ne5Lrz3jZF19/xxLhCC"
        "W6t/1Y7oPJemKeIl7nIkKcfHxxwcHoE2iBnx4cfPUeMb/I8/+jP+3zdOAaTFmvzv//kkvPG51/nog0e88brhF776"
        "U7z3nb/g2mRMPXtGStVDQPQrD634AQQXgzyIl6gPb8BMQiMNb4Ptex7xQjTYS6NzKYIK+Gq5tdwWHmZp9AF3kRsZ"
        "MaDj+QoH4Hzz/nbo6wiVV129aBDXlp90OmAQi3jBmEAmmqAUtlwSeu2Wpt3tvd6434ShjqGGTP89CVBH3VOjB78/"
        "SA0mi2c3KuUQL2jtwUGgxogZxO+uclfv+cHnzrqd5aKaxC+D5QdMqhEviBGCdTGIiRdMYuK2lV7RSzTAB6Txlw1l"
        "PVh+7P9QP/2qfInt6crXoF0dD0s17+MaW0A7vi4yWeWjHr42/uLRDqwt0GiyVCNeUbkSrMQ9+T30uYJR98fTtCMy"
        "7snBJCaxqWsK69DBUtcls2JJ7TXPZlMkv86TJ8tu8vclgI5Z/d7v/SbPHt/n7W//Kb/2K79Aqj2Ho4zF/HTFANg8"
        "IShkygwygIsSWp9A+wTVTtCdDMZkVK7CVQ6VKDKToRKFqxylLUlUMjwBbThX/+a9F0+woSMEdGPR1uAqNzix9vW/"
        "OdnUlbetvqHvNRrdTKCWEbb9qn29NgG24bd9f1f5+/C/q78ttKUd/D5P8saophEjuMpRuQqNJskT6mU9WH5//C5D"
        "f23/N8vdhp9NRtAfPxUUYqT7vv+8tCUaTT7JUUFRVAU4SEcprnJ7x3fnc4H5sohbm6KoWq9NSZguSp6dLTh+9bP8"
        "m3/3Nar5+p7RJgMACL/4K6/ylbc+hwo12pUcHY6oFvPo7ND5LUjvwANQ2UFnsH0i2mZKp82/LyJCLpfLzi6R5zla"
        "a+q6pizLvdmP9onA7V7u5n54K7JnWTYoZu9rf19s3Ewh1jojDV2tc9G29rWW4CH87tNR96Vea9NN7+r/PkeYfrqq"
        "llb66d/aZ5fF78Vd0mWritTHzxCtDKlrfftS6+B1MT+L7c+7uQHYACZL466OcwQVDyA9P53z5Pkpb7//gLe/XZ/b"
        "MN42K+UP/9fD8NWf/1XEFiznJ/zp2+/y5htv0A8E2p7iao8Aa+WGbYB7dMjQyw/Xz5neFun3EKhOEoyqkcaopNIU"
        "pTXaWBJTN0czhwc+bEkf3cHEoo3pcge2RFvXdbQDmHSQiPYSqDq/B9/mj4uDvGeCujIG5QjRTrEW+13iScAh/IoZ"
        "ZoAmGW6/KDU4Qe2e8TNjgyvLaIht7CzSGGVrQGd6mAHsYVAvkgF7KxPoMWDZMtG73IA7GITWmixJsNZGexKK8Xjc"
        "2ZdG2WiYQW7gb83GgGJ0dIQXKMuCpV1iJCUfTbiWCxyV/P7XPtjqLbJNAlg5Jx7B/BQmY3j2eNPy2MQQbLa+R3oV"
        "TXfbdsfgefItzxXrcNd3LUz09vdb+9FyMfx9lqza0drrWtiWo0ysp9F2sB5cHWH/vW57UJ3vz676bbX9vbbctn9D"
        "eLA+fq+T1l8iunYrc77/m/jd1742LsCu564+3+9+/+ty+Pvj61DW4G1srwJqF+836WNb+fvoax8Mbhgfu+izT38t"
        "vTTmsM6E1z5XJuJpWYFRkI9jvYtlvA+Dx8lbv5fzz53A2RKSbLVbYUw8nlPVcGMgnu0QA4CX6UJeXi+vH4Vrp/j7"
        "/wElYVgVt5CzhQAAAABJRU5ErkJggg=="
    ),
    "w_lily": (
        "iVBORw0KGgoAAAANSUhEUgAAAAoAAAAICAYAAADA+m62AAABRUlEQVR42gXBvy8DUQAH8O+79+7dtXd6TQlKghil"
        "hIgYrd26iD9AKiZhk4jEJBhF4tdiFV3YKhIiDP4CBhZEh6ba0x/Xe3fv7vl8yNph3jhaL4uV3bkzK0WLXSEi0BRA"
        "Esyteue/tc7mOOARACgeTJ0OjqRWuR3JgCjWDmxEvhm4tTb/eqsuPZ68ltjy7vx174hWCKxWJC2P+SrGHwkQRibq"
        "aMVNuL5SIFo621cgliNDg9EOgJBz6LoBAOC6rqWctEkIFGsKgkRAIZiJmMXQFIWSOhI0wW0nE/aP8ovhrTGLDkxn"
        "ZwTHRBiTSFFDCwWFGTvgMqlMrYfqMeetqu/Qj6fPy77cUNYwMnM0sqXs6Jp0IUlIaeOnXXYrjb2r/dsNunaYN0rb"
        "9zdjuckhEiRnWxUhum6XeXX/4fu9sXh3/Pyys7PA/gH1IYjIVgL3JgAAAABJRU5ErkJggg=="
    ),
    "w_log": (
        "iVBORw0KGgoAAAANSUhEUgAAABwAAAASCAYAAABIB77kAAAE3UlEQVR42qVVW2xUVRRd53Fn7jw6bSkQiCAIBSvE"
        "IJYgaOwgLwkkmhinpGoizyZG+cCESDTkMkjApB9+CKElUAXF1A6PD4pC0hQqpliwvhI1sQUhiMES+premTv3nnO2"
        "HxjiB0VTd3L+ztkr66y112YYXTEAtK5q3txEUfSrRDwaGRhyd3m9uV0T43E/3d6uRnrIR4PmJJMCAKIhnhkfD0cj"
        "HEGE4x0ToUfS7e3KccABMMdxuOOAOwB3HIcDYBL/oyzSg5bREAC06xoUclkH4LN/BgNg0uk03b2cTgMARg2YTCYl"
        "08MSyoA4kyFLci7t02lgGjJAMpm0F0ajJ6Xxp7vKKC2k5Wn+0ugAx4/n7ZmMP++ZBb4QYTAA0XCUSmE9tCk5fwEi"
        "T3xXUnTz5Dg7vDTIu4gYgkccYYaOuxoSEftnTyJijuNwumOQu6e2stJKZzL+micfW8nBHxzI5vSw6zGlDAQxqIL6"
        "3M9ePCoCb+lg/23t5XJQQQGGFIbz+X1sBAcCAI1E8I2lz64KsaBZeW4UWpmIJTkHwTcahUAbaUnuG4OwYeQHwWUW"
        "stdp25b72r48y1LNzSJ7/rycNe/RKcG1m5+oglcekZJHuLVrWsnYlotdFwYbDh++lUy+yqfmLpWUFBfNlyJ6jHxf"
        "GN8nAXAOAuMcYMznVigU6KCQzec3iFz/qaF8SB/p6RkCAMdx+F2Gb+6vf33SzBl7IkKQzOXZhFAY6voNfNPa1u3+"
        "fuVHgoJhfXNK7Vh5Pq8AX5PFLCaZhZyniMmQEbYtFOjjAeOfOXCu48idaQVSqZQAgEwmY9grW7eWx+zYkobt2xrW"
        "1NW9kDDmWAkHxsBA376lB367LLibBRkXgfbBievAVzzwAgMIMGkzEbK5DEcxVAicvW1tO/7Wg7F7yCJnT6v4Ijec"
        "K1+Rern3oy1bji9btmxumW2bMhnsiHD1vO8O+iFoIYwgbsLCcMENV0zEYoIsC5F4An1DuYPuYHbPoY6O72srKy0A"
        "YF1dwT0j6q1366qgaEVrS4+zeHGxXVdXl61NJtcmYqLR9fuGpVRhxglhHYOgqAG3wq7yc4rRRVkUD0NaXe6USbun"
        "F5d9aAmrxfW27d2+nYgxRriPIwHc+etZgLjR3/94LCKbogkxpYA8iGtYfgxhE0e2UDBDBfe5xjOtpwBg9YY1Twvl"
        "T1i0fHmzMsBn3Wcj7elD3kgOl5ud9+aDzJL3d7y9O5PJaAAawNebU6mn7IQ10/O08bThBhYJJlleBH2NZ1p/AIAX"
        "N6w9GCsuWls0pqzzp6vXIQxtXISp/jkiNhJDWfbA2EPxWElFzWubB7v/vHY6ZOKs4A3huAv32pXebxGPMQyHqLQU"
        "6EcvKuJxWbVq1YxBqYJh4386q6JidVE8saCz48LGox/sPZBKpQRjzIy4ZjY5ziSE7NMUtmd7BR8yHAWBgTEODg5G"
        "ACeCxQJIFsAQoJiGYUCglCKtpe8W1jfu3NnoOE4onU77999rRGzp+pqJC6uWt4ybPHmOAteAFMxwCOJgRkAQgzFZ"
        "CBEARJCcIxaL0tXuy+JSZ2fNifr6plRzs8hUV+t/i2GZymR4prHpj5kVD6/s+fWX80pjutJEjATnxMHoDktIDSYM"
        "oAxCnOtEPC6059ecqK9vqm1osPZXVwf/Jff/ApaFSOjmbhvZAAAAAElFTkSuQmCC"
    ),
    "w_mound": (
        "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"
    ),
    "w_reeds0": (
        "iVBORw0KGgoAAAANSUhEUgAAABgAAAAOCAYAAAA1+Nx+AAAD30lEQVR42k2UTWicZRSFz31/v5nJ5Kc/MW3TH2yg"
        "tFTFv41Q40IhVEtXxWVVpJhC3LkSGWZRXKh1ITQVQSmCm24sdjGKINm4UqRUsBFTqoE0pQ0Zk/nmm+973/deF4ml"
        "d38PD4dzDuGRm25Nm0OAudJeGJxtnZzYPZkdrvJ+tbq2ejrZ6v1+WQQlhCzLrE7mwsT47mvOjbj+ol669PHV1bOt"
        "6czv7aXFlSFZaC9EAKD/xUVARBAAOPHG4f1PPvf4d3sOjj6VD9ZRSY4EhpitB2KC0waaPWpmCOv3ejd+/+3OqR/m"
        "l5Yf0goIBCEA1JIWtanNr7/7wqc0VB4IevPowWM7jtaGpQro6kiBSBkl5AAIFBIAsGISDZ8kGrdy599bKdibTjXc"
        "/eVe5/onf1yem5vx1Gq1VLvd5tkPTl5qPmZnS9NFdF340cSq3lNwfYgukWINCnUADFCAqLhNqpCiYWcaSqUGFDdx"
        "724Xt28tn1/4cG1eHz9udjz/8tTFxk4/G3WoCumLeEbWUMp4hrJxS5AMlHGAFrAGoARQBAgARQRwCmHAoMA2S3BW"
        "v3b82aO5aYzRuN87+s7aoF/2Q+WTr4Oihg4aNa6Dc4VECnAKgbasVWwBtlBM0ErDKoNQVdqCoaWEMYzJfSPSx86P"
        "zF9RfbPH1MG7mp6RwI5CEQYqLweaUh/MEVpbjA0NkNliOxUEIoJSGhBGGSoobQBttmCIoZOlEBCM8aOzeWU6kVHk"
        "CRN6LLNFJUiRoRxDJMFqhV01jWYmiJwAJDAxEhiRBSEylFVQyiKJQWKC5RqE/RbQibdOvGgZvQe+fDobaT4BSscm"
        "9+9+ZXx8KCldaEEPo40uam4DERWSBESpECghQYHJgZFBqA6WDIMS4NwL3x4m2u6CPFq4l94+dPrwM1PfTu4ZLUnn"
        "PnGOivuIVEJp3kqQCUgkIO2gtEdeqBRTXTgNYzNnVayTKm9X7xkAOPf5ObuyuDhSN/xV0uFr0b0vUK6nbnfDQW1C"
        "qESRPCrxcE7DOgPrazCWoOFQ9sBlj3UMFpobqLoRa3c3zv988ad5mpmb8Z3POuWZ1qtfThwae7OoNpFUich9iM7B"
        "6INUhbJsglMTzgLOE7wjzgyJIZu4gvtn6cGtYlPdrNX2uc373Plx/vrlmbkZbzC1ZYseGvbU3IX+Pa4SMsvUJHAE"
        "UwUgAeKhxYGriEERwTaqIECmjc7Xixt8V5/qzP+yDPz6cCo61CkJAjpz9Yzyf/sDQfT3VeCpECBCVrEIhLaTRAQN"
        "BsdBMBY2Fv0LtUyu1Yx1d/7cWFq4srA63ZrOjuw9khZXFh+O3X9eSv59f9n8LwAAAABJRU5ErkJggg=="
    ),
    "w_reeds1": (
        "iVBORw0KGgoAAAANSUhEUgAAABYAAAASCAYAAABfJS4tAAAE10lEQVR42p1UW2wVVRRd55yZuTP3Xfq6LYWCQAul"
        "1CKKCCUtERMeGiJ6+0FEDIRWiRAipEFjLBMSIEESTXikVfgg+NMK+oMhEkgbPjAhkIoUMZJS2iJt6YNeem9n5sw5"
        "xw/SKBj9cH3unazHTtYmeAaNjY0UaKO23e7j30Hq6uq0dMElKxSecdId9250t5H9NW010ia2xP9FsiXJAGDDJwtW"
        "N5xeoTY2LlWVq2bnTooCAH3aKdBw8I0luw+se+/JrFr7LwGm+5xIVxKp/JgWU3/fTRIT27bV2g+qsjhT50Vg7MTK"
        "jdOq9u5tF8nkE3d1TYv0f9yDCp1poEzXqNTx1J4qpUh1YzUDoIQzrnl6JuZZaerrXowQKCRbkUyCNddf41BPYk4m"
        "9IkY9AgFh8Tl76711zXV6clkkgIAJYSodrvdhwLhQUfygC9UkKlxlhoEgMHOar21FWLr12s3g0ABQFlnmbJtWzp+"
        "cLejLKXFw2TtzqqPm+ubeWtrqwAAsv3whhWMaa98sfPU/pd3zMyfWzG13wpbGOhSv6iUWvH9wYvDL36Y2Fa2rPTo"
        "0BA7+cP2S1sA4J0Di89Ep0XXj7mGYsogFrdQGClqSw2mj/dceXiGlS2ZdZ5HHtVGS3Bfmt6heGFOETMiMhCNJhzX"
        "eCtv/swLfnSgLlRglvpa9gsojAeXvTrv7aIF5kbPIO7DcVOTjCAvJ4eHzaxZAw+GVz+m6bPand6by0OOeaqgNPGV"
        "ZplwOIEjfGqZvowWWLO40G+ZkQQCMV1JElYF07SGoKGAwIjkigVcaoEwTzpUkO4H/Te7envWXTx+sYsG4zkiN1FK"
        "suJTeSiS67ucgCsC3aLQDFeFY1LEsywVsHRiWAYJhXXJLCEV5VQRCUopBAgc7muuqzAld/qulzatSWgVJa/9nD8n"
        "XtQ/1svT5LHSTQeedATROJPEkYQKRoiLTJqC8wnouk8hJwAhIHwOIR0wgEJpXvFzJeXW7FB5JHD7dZqfN6MoYk0V"
        "jzOGPpYmulTUhaZYz93e22NDAzQU5H40ZIL6OhiASFADVR4G7g9hdGAURDigQsHNSCOT4ciKZLt5iYLpVDgKmRGf"
        "9nb2n7h38499ucacgJXO6XjUF69K9cmDIeRpWapYRibyEXECKAjnQ/Oz8Pt1F8O/MiR4ArFUDD23+naN3h0+xxwS"
        "UGkJVr6wcsRz+BqTBEfPkq+2XIp0XNXuhL/8aNW7Q3u3fn5hdkV51NDiS6ln+nAZzYz5uHtnFF2dKchUGHE5RcVV"
        "FplBpnc02Yc3z6+sWDk2OHKCAMDGXTu2zV9UeXR4eOjqoe0Ni5+t7ro9bx6bVlL8/ujImH/7t2598P4j8HEJTeiI"
        "mCEsmDvPr6mp0vq6731z6szxrb1Xeh2tsaXRsGvtY58eOWxFSfDbuqYmvVBX60eHJ7ivuEkMwX2aKs7JziWGkaHp"
        "jInsCIdOLcAlYAIwQxHV3T0Ab9y50fdT30R9fb1OJntv27as3rTJrFm44MeS5yuWp8YFfEIB3YOgDkB9EKrBcyWE"
        "p4MIDUwwaJKo+z095FbH9fpzp5ubJ7n+eiotLcbI5cskVJC7OxbP/izDdSEIY2AuPDnBBHGZogwEARBhQHkEOjQ/"
        "ZAa1gf7e7cf27TnS2NJi2LW1HgD8CaqWN8srB08GAAAAAElFTkSuQmCC"
    ),
    "w_stones": (
        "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"
        "AABJRU5ErkJggg=="
    ),
    "water_blob": (
        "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"
    ),
    "water_notch": (
        "iVBORw0KGgoAAAANSUhEUgAAAEAAAABACAYAAACqaXHeAAAV/UlEQVR42u2ba5BlV3Xff2vtfc599O2enunpeeqN"
        "xAw94iEaBOiREdhACihVEWdkE5crUmSPiIPjSuVVqZC0WkU+JJWkUk6C7alQBuzCjpoQKpEB2yqggTgI0+iFWiMN"
        "SPPueWqmp/t233vO3nvlw7nd0yMN0vQIKQ7xqTp1z+m+95y9116P//qvtYXLO4SxMRudmflrTz189Kvvuf2Oxi13"
        "fER8c5jFwmO+iamjW0Q6HUjqEat+qCsesnRtBtb7BAhAFKjVoO4h95BZSYM22j7Jc49/J+57bNJ+7o5rfv2hmZnP"
        "TO3ZY1SPWPWhlymApd99FGjy+h8CeOCuVzGHVyWAaPffL1N79vyDW28Z/RfrhoYkpJiMhGkCDSQiiRKkxJmhBi6B"
        "JBA7f7J0n0Aw1AxPIpOEs2qAZoaZEaPQNQlSb0ljaMvnx8fH3/+RzZuTmb3uAkDuv19Gd+/O/tefT33+hdOno1eX"
        "BEWSQvIoDiUDy4giJIGoYAom50+W7hUMIYkQUEpTokACRAQRwTmjJpasMy+Lp49+dWxsTB+amXEiYq+7AABGp6a4"
        "dktrc03MEQMewYniEDyCN0UEQjJKM4IZpSViSqSUCNEIEWLiRZ8R0Q5CiUrCacC7Lpnrlv2tlK9dn/3OdyY/90fs"
        "J5/as6f8v2ECPDg9LXumpspNsTgm7XPfsRQUrwlnqEsgYKIgHhVD1XAYiiFqlRWrVaf0/qagDjIn1JwnV8VlQswc"
        "pa9TaE01Boasu/2BX9r1dx74/U91Kidq8roKYNeuXe6uiYn4iZ3v/OQ3/veXDuy4cft/GOxv6aKlsrCCMpaElOga"
        "FAZOFG+KiqLiEHGIaO8URAVVwSmoghfFR4+akpLQScKceRas7rqFUC8W78hi+MzdN93w8OjoaCZy2fPHr/YHYyMj"
        "OU89xSdu2f7JDc38/r97+y3DfWs3fiPP60RDkijiwCyhKA54iYW+gsVWdp8wMUBQtPIhiAXx0i1tbv7cYgnuD6+b"
        "mkof2TWSzTzXsD1TU2G14XDVAtg/PKyfm5zs3LNj09Z5qaXIwHvC7PyBchOYqCSpgpRiiCTkMhTNgIjhqeajeMyU"
        "BJF6vytbW76RNo9+4vf+9M8OmZmISFwRHl8zExCAz01OFvftWH+vLYYb5uYLldamd2pY+HeLZUGALKqSEAxDKBHC"
        "qocVxQhiJElAwFkHoQDMv9BJRa1/w51drd2KRd7xjnf4+26+/t777thx7wpdu+Q3uldU+TH0m5MwDuzaNZK/f2j4"
        "wXVq/1R98xprDNNtbLByYGvKN1yrIe+nMEGcQzEsRlIwDL+qxUkqRBfxEvAuIhIQKtXKNFOvGofXtDZ/4B07v946"
        "/uhvr6/Hf1av+zuv3NB86/ZDZ7+4awwmJy/NFF5WA8Z27vTj4yQB2z066icmni7W1PKP+tpA0Vy7JbU2XEt97VaR"
        "rOUSvorjeFJlAIhFlHARJ/AKJmAJrMIGFTowxBKYELWunWwNrU1vvD201lyreetvxGSFdLvdAeSjZ9+ysT4+TnrV"
        "PmBs504/PjkZ7rn1bW9dDOHYnkemjt9z28hIjHGhpNZYdIPSWv8Grnvju+gOXsm8qwGK9xkxQSwDviwg+soprtLW"
        "KqSoiDgUQUQxcSTxlK7fH1lYjKHd/VqZDxPLM3keOmmd5mXWX//u1h2tD31o5O1H75qYSLtGRrKRHTtgZCJcTDAX"
        "NYEHd+1yn/jKV+Kv3XLTnWubtUkru+8fWedLRb/ktdlX1jfB0DZxm3ZQ23gDDAxTuhrB1QjiMRUkKi4lQEjkqzIB"
        "k4RaRBXUKSpAUswqXBHNk0zUuvPeOmfUxQXqhtTIkle/+YUibHk4yn+/efPm2sSjj3Ynp6djzyTkJwlAx8aQyUls"
        "bOdO/4mvfCXed9vox9bVa1/MLHYzka3NTO8UX8+L2gayTW+W/Iqb0I03ooNXYrUWQRxRq9MASYpPgCnRslUJQA2c"
        "GagH5xEEs4QFwywDgdIcQiRzCU9BmG9jRUwmmS6W6Ztf/u4jfzx9+HD45Xe95T/evn3bL1y7cf3hpw7PzOweHc2m"
        "ZmbS7tFRRrdsQXaNjCiQJqan2TUyko/smg77H3rrnUMDfQ82nLMUyswkmjkJ2hrKuoPbxV9xM27jmykaW9F6P0og"
        "UlJ6T+HrBAEJUOtECJGueWwVAcfFgKZIrOVYLqgaPnXRVCLaJHlHJ0K9nKfVfR6O/QDd/wTZmRmbX5iVU2dPvVCG"
        "xUOt3Lv+vsaNmXO0u52TL7S77/uD7z/xw7GRkXx8etqA4KZPnrTpkyffet97d2z6/F9MH902P+qjLd7Wcu5OK4mi"
        "zovmkuV1Vxu6QvpueA+26S10B65lzvXTRSmLQAwdkkGXjGBCiqClYcmIsjq4kVnCRyM6RxAhIWgKaBlICQIZHQN8"
        "Tl6vkXlYU/dkzuRMe55uudBoeNvUytiQxyI0rIw51h+Kzj03DPX9t//01I+Of+zGq9ObNwyKu+fW6z9101XrvjA8"
        "0PfxG4b78s888tSf3Xrd1e8ZbLY+JK4Z+weHvWutg/oArS1vpHbdzXQGruMsA5yLEJMgIWHlItESBRkxOVICKRKV"
        "JPyqPKCLERcjwWUED0lAYoKygATd5ClEMQfOO5qNjKY3YrnAQijI6pmt6e+zXJK5ouPq4Fy0KCHk893iV7Zv2nA8"
        "C+FmTTYl/+R9NxsQQsC8J+sE/6lm1vi90Lduon/omrc3NlwT3eBWV2id1D9EWnc1c24N8zFnsQSJoCFA6iIoweWY"
        "OszAx4Qzw9StSgNcimgySuerFFrAWURTgRhEzYmZw2VGzUX6tEMrzmLnZujOn6RGh1p5hrlD+3hh/17S7EkG1LBi"
        "gW5ngYG+JufaCwBflQc+dncBZAudIjXreWyH7ol/PfFHV9z9ix+/8qo33fL15pYdb4itrdZxg7oQFcuMZEaMSoyQ"
        "gpCSgTkwuTDcLcX/y0nW5CKoXipiRDWiDpwH56sM0zsgdJHYps8HXPcMs0d/xNzBvaQzh+kLs/P54lyt1pnLGqlg"
        "UfPqkf/2tz5rAKpKSglxedGNKpYPdmJ9fSPWN/iuG6SgSTCHasBSIkUhBiohJIHkXurpX5UA7KW/EyOliGpCneG9"
        "VIHCScUahYCjS90l8rQI7VPowulyuJa8dc596u/95t/8l3//r3/461p2NqWsHoBfkn/zx08agPOeGALO1wjR0Q0Z"
        "3ZjRiTWKVCNaDcHhtbLrFCFEIYVKGwR97QUAJIuIRJyvGCLnQV2lhQY4EhoTmQRqdGloQSO2Y0s67oXTh8cPHDv8"
        "8Kf/1X3f+fV//rvVa/7h105WGiBGMsFpjRRdRWV1IQbDkiLmcRVBR7RUCSAYKRoxOoSK/XnJ5H/KAogpXagBruIQ"
        "XOYQBQtCioaYUXNQ04SWbTScjX154U4f+SEbr9j4ueOHj/828Ij8xpfLaqSxC66GOkdZCrkCRcVRu2gV0lconFS0"
        "dTRiCSlVZvDTF0A67wxW/D7GhGjCOcF5w7mKTPFZ9Z2yELBKKEL1qSS8FGS+XdayeR1a13CnX1g8Cfy8j+cqD20l"
        "SOYoVAgBJAcpq8mTCkiBpJAaNZK5HlOrFZdv0puwXITauKSk8+Kmc7F/Cb0sSTCLpFQlTEWnJJYFIXpEcqSHSKNV"
        "9YY8UwbW9Gf1/j5r+1RK/8Aw8AOf2tWDa+boFlV6ZAadshq2p8SsxFJJwlhchKgeMVlKW1C9LC7iUimIC2Fy9bKK"
        "Jg9GJGKScLGLmuFMiBixV2iJgKmCc0QcQRDFslAxyc4v82lJEZVK4+hFtV6FJvT4eUExlhyevkQ9fyLvJaslqnoF"
        "g4s51gseWkWeil13qAVs6ftWASjtUesWYaEdCbFEpSBZLgDeemxS0ohJJOEqAmB5gZUSh0hV3NDoUHMvP/llFU6v"
        "gnh+BSFYj86QahypAswkXCUEOT8U1UoA5WKgWOxiVrJUSvCp52yC9igoceejF4B5kggmHjUjF7eiqvGX45DllNsq"
        "Ok4qJGoCqSdHFUGSh5CjkrHEpHvpCWCJiVUz8lQ9NFKpkeFIS3DW4DLrkK/NYVJNFCUsWXOv4oSBYZDAq1a6mGp4"
        "VULlPfEVjQtJBE1VSJFkleos2Y/Q87bLfu8VB3XxqHA5DlAu2VgCK0y3FzHMVlShU5W8qUDozdtHyZZfFMWDQjRZ"
        "rt5UdUdBLzALucQJuEuqA7x0Rj3bvsR3iQlO4CX1EQHTXpRKVkXP3EhOqvgI+CWvKT3nkaAiNFyFphAqp2cvC9Au"
        "rgWvUrVXqy/uoo6yt5BqPb8ZSJKBhldfHP1ZOP5KAH8lgP/PD/9itGq95GFl15LZhZ7PflKS8nqE/dVGFLlwHrZy"
        "TlSl+J4qyPKck4FaehkB2MXxmLweArBLTpyWlqrCA0aV91RYJy3hgF5yxTJ46jVt/Kwcwvkeo5ULtXTvYzy/qomK"
        "W0upopn+UkHeV5NSxbiMCiERY9WjVCVD6fxXUw8uJhI/I/MHs+XJ9jglRBwpVSvvvV/ibFyPRBBSdJjFXqb9/7YU"
        "RIQ8z6pCjYCZos4v+ytfa1QTdJKIppgIFCUhFL0Y6cH8shzsRezPUuosP2VSyGQZxf4EZ2cvYlrsArWvfLbh1Mjz"
        "iiCsuKIS7yMh9ExgcFPFieVEih7DUnQD7dkFum0jk7UV/Q2EBJk7H1lsqduzN5aVDto0kao2CZzoarWWgPVot+VO"
        "uuq6l+2JVmNCBFsSlAViz49VwwqE1KXmPBs29iHWQWObVp9jvt0zgb66RcDVBTpWUePERFdLfK2GF2hbIJnH9UKk"
        "9D6XUs3lSPKiRKniGmTVeCvJUi5/4Rqv1IYYe+FYjGTgVSqqzgI+M3zNgA4qXYY3tGjW52mfPcni3Fmyskl7fqES"
        "wLmZWQcw2z1rUhsUyZrkvsbwmo3kziPqOH5mgdn2At3gSIXixOO8R02wVHWC6orQsqTDS309qzWNJSrhAmZqBT2w"
        "FKmMgJAQWeobMLwz+vodawaVPDMslRBOM3eibT+efkYOPrefrUNbOHL6aALUn3z+0F3Ag4uzM9ZYs5k1Q5tlwUiQ"
        "4rp1A761bkDqzQU61iYViuRrScGTUokFEHHg3fKKXWCpS+qwWt8gvZ6gFXzgkqW5JRtJJaIR5xTnDJ8XqAuoJpq1"
        "jNx56uKAjDNnT6bj+/fr808+Hg/vfz7EjTO1w8ePKxDcVdvfO70we+ap4wf2fjRFsb5Gozxy8ED27N5pV3RnzWdR"
        "8obSP1hnzdo15HkLELrdBbqhiyg0GlllcUmWlV1W0Eer7eS0ZbT5IlZIesZkESjx3mjWHI26sG59xtp1nmZdIBZ0"
        "zp2lMzdfds7Mloef3Zc98/ijJ2ePH72t1PCPm+Xs423VbeL4OT8781QOfPH4gR9lat0vDA/Vs+P7nzpx6OiJ/1m0"
        "h+8VXUgbr7la1m25UuqNGhKBCCl63GIFKMpQkHCw3Mwgy3T1TyMy2AVWlDCt+g+9Qi1XBgbq5C4gVpBiSfvMaU4d"
        "O5ooQ1azkB378TPHTx957kN7v/3Zx8HkAPJFsC9WPuDUjwvA7/3exB/29d01e+JI35b23KFHD3zrv0z1ve9Xv7bv"
        "yXJibr5rVxYN+gYV5xw+rzE81GC+nTF7boH2wjyQk7s6Yh71Vd9AilXDk1NddZeYiixz/FXEsWXaJ3YLmjVh7UCN"
        "vqaD1GHuVIcUI0V3jsP7n40HD+51Wdl9YHhN36HFM/se2/vtz/5g584xPzkpAcYURHtlj+rYuXOnn5ycDEv3V+8c"
        "qx+YHO9cdcvf/oUbbnz3f92+4za64vXcwsm4fuM6f8WV1xEsY3a+YHaupNMxnNZxkuNVkQixrAbuclklnLIeNK8M"
        "Ki0LwKrqtHVY0+8Z7Fc8BbNnTnH8wJmY00h9zcRz+x/Tp6f//IFn//Q/P7D8yLExZXz8JW1yfufOMQAmJ8fDzp1j"
        "ftu2LXLmzMNpYoRi14Zd7tEDC083UnB5svaxmSO1vc8/6q++ZjN9mWfN+i0MNpuoZpyKbUJZos6TkuIEnKvW83Kw"
        "pLwYz2vVeGlEBvrrtPqEWM4xP3+Cw8/t49C+o27T2k1u7VUb5wYk9De7naNmJh/4wD9qDg4e7EyMj8eL8gGTk+PL"
        "N5OT42FychmNyMRdd8lIXJzvzB6ZOnv8R6NnZ45x+tDe/zHYtDsXz55MgwNrtNZqUETBa6VPK6kE7TnxdDkSsIT2"
        "dpAsa4UY6oV6w9FoCKkDc0U7nTpxWGcO//BbtcUT+841N9/bOXP4RJYWn73rrgkdHDzYmZiYiKtnhESMkRGbnnro"
        "4Fxn/4ePHXxsd/vs/l/c2nK/0SBRsyLVJNLIqg4up0KeVRg7pWr3h1mVXF0Whr8IDDYxklT5ei2DWg6ZszKvK81m"
        "97cenvjkrx7aP/XxM8ef/vBffPsL34IJXm7yl+qjL8iI3vDuu9++ZcvmR65/0w42XvNGP3z1duZLz6nZQKRBUSqh"
        "0KqvgMrViFv18iMpYuKIIkSDJEaSEu8KNq9vMNxSzpx4juf3PRkPPr/XvXDomV+7Um76/a997Te7L2fzLz4ubWhj"
        "Y7p729/yWXZD7cnv/s7hoY1vOr7YlTvL4Ita3xrnm3W05jARQgkpVJ2iYgmV1NsZsqIH+MXXtkRcLPUIy/ndVb3q"
        "VBLDadXoMNDnyFxhh378VHrysUcWjh15fiw7Mv+7ef799MEPftBdd911Mv3pT1+S7l1aA9/4eNoDaXR0N4CV3W5R"
        "tCNFx3Hu7Bza51m/dSOzc4n2uS4uNcjELXeKl+l8SLskpjZW5avYS35EjJgifa2Mmk+IdSkWzhG7s2Lt0y9w9siX"
        "p6f/pGDXLje5Z094zVjh0dFRALZvu97tePN2Nm/ZSLPVJKvXMOltlLCMJJ4KL3kSGUkSSXvnxa7lwuvoIsklkovE"
        "3nfFRUSNgYEaqhnz57rS37eem266/err3/jOb7/9fb98O1T7mV5zWtzVYsjqxmJ5To8dO0p7cRFxvtdb4IkIQSGg"
        "1R5A1er+Es6oEH0guoIoXYIWJC0QF3Ee+lpClmek6EmpprnvX2zWh4YN3cHERHzuubWrmtOqpDU19VAa3b07K56Z"
        "euLEopOjJ069+8cHDwqZ6qatVxBTzty5iMXze4VFIKpgS8iu97nyusdSLl8LhpJIVu0/RcC5xEBfXmH9MtCZOxWO"
        "HfxRZ98zTzSPHNw//uQ3r/j3o7u3+amHVreP8PKQ+i4cE8Sr3/Ur32usv+Kd2972tvTu975fC2tw+HCbWDZRcoiC"
        "qBKWvB22onS+IsCYXEAoOCJeEkUoSCQ0T/gsMjzUx/rBjNkTB+3E4Wdk35PfY98Tj92//7tfGu9p86qD7qp3jY3u"
        "3k3rmWfE7nq3Llpr3WwBqdYk5TllkffCVm2ZpVGWNKDH0a+oKshyzmcrSC7r0bOB5I0gAuIJKIspY9E0+NYW3xwo"
        "vjA03P6ThWvk843aRn16ckMa3T3D1J49r60AlqnVarwfBb4P5K8Txxl6Mv0ycDdQ9t5dXO4D/w9ePV2YBIFtNgAA"
        "AABJRU5ErkJggg=="
    ),
    "tiles_sheet": (
        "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"
        "TUqyCkWt1vB833VdSZY1XbcsJjk7j0zWq1arW9u7iBWn928aFPj+woOlodgEgC3N00wnn8/bWlvdeHBQf9uaZ0UwlksfKqC7"
        "/q7mOm40lkvbjW210wOLlqW1+bv3lG4HlfSZn/0sANSqtYX5Bc8PbNteXlk7dvy4bhjLK2sAsDC/4Dq2YEvLK2tTx2YFngM/"
        "WF5Zcx3bdWwcKKNjo/iQY8ePs5ubG6VSaXJyqlQq3b9/n2YYjqFz2azt2NioLIrS9vYWnqN2DcNIp9OynNrY2Gw2e80ospzC"
        "EQAAqZQMAJal5SRGV3qllA5g26bZXz8zCpxOv5pE6kMHkNNZ09DcIBZYKimM8vhWL9G1dYHjO4oahDSqluP5TDqt99cBVxTF"
        "siwMrkcmJrrdLsfzTJ9/xI4R0tJrmKbI80hymJaVz+exrGIZhnWUAHwvBMvdC4GWZQFAciF4L4SOFuj9MBm4+5oYvRC6Adux"
        "IwCwtbbaaemuz4R+yHCrqytKtyOIkiRJ5ZHy6sqKZVqark3PTC8tLrqOvbq6ImfSG6trmq4BgNJPUfE6Off8IAwCz2+IqysA"
        "IGfSciatGwZ7f/7+f/+Vr5RKpWaziYCt6/kAIImS1Z9gsrq6BgDnzp27cuXK1as/zOeHAKDZbG5ubACAIIrpdHpjY7NWqylK"
        "VxKlZrNpWSm0u057z4U+7Nw8cNHcLwAHXpoqgiopgKEwilrN5tjExNGjM0vLq/v7KSlBEKYmJwLf1w0DeJ6he6vZEk2PjY2N"
        "j5bz+Xyt1tANwzZNOZXyATieD8Kw68ZdYC3X69iR6keKolCxGTIcAFTcPXjAcj0rgtj1FjZ3WEdhQkCZHjkWxJbr6UEUu95G"
        "1wZKZkFpBSwE8dbGFgDkh6Sz5x6bO33iG3/4n7FB5SMf/Wij3lC6na2NrWwmu7mxqXS7DMvmh4bwmesra9lMlpzjddex11fW"
        "AODYseM4LKjLTz115uyZ48eOZXN5Yo4A8I1v/JEkSqi/3/zN30SNtjudUydPrq4sV6q1q1d/KIkSGRz/8l/+CxwW/QkUNr78"
        "Ky/lGCr+rx56w5hiqDiMqevqmbt37378xRfy+Tw6sdu3bwPAx198QdNNdN0URZ2YO6Yoyv3FpeLwMJniRtP01uZmV1E+/uIL"
        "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"
        "AcB3HU4QB4RXNXX1wSIRI+9ygvil0+IAVAngrt1/n2cGkUjEOsZGynZj+2BWlYQqaxsPsDHPBg7O/cbLP/fZm29fe/tHP2ZY"
        "1nWcK88/+9nPfWZ7c+tf/5//utVsvvuOjs2UrWYzk0kjXYiNK7/z9/7ut/7427duvvc7f+/vEg+PtdP6yhr297A3rl8/c/aM"
        "0W9G/OpXv3r16tUb169//etff+aZp3HaBU0fsnwLxzKSKH3uc589dnxudWVZSyzM9/LLLy8uLl69+sPV1TUI5xiIDVvvtGro"
        "ijVdIdVOCBTiVrvVSiGf41ghBAr8IApc09CCIFC0bh6ACQPsls3kyxcuiEuLN5GVch3zt//230Kc0ksQha7r4qqnmFLisbax"
        "8c5bb/323/5bpKOW57h6o2Fa1tGZGXL78tLS3IkTPMd5vv/KH/4hpsSIRJKmuwHtYv7luNG2YlXrDaq7B1Xu4ZSuh1G8qhoU"
        "gGVZ5CECRWFfzs3rN/7K3/xrxAS/8AtfrlVr3//ea7duvveFX/gyn5L+z3/2z/H8zJlT9+8vblcqp8+fO3b8+D/6f//Pn/nZ"
        "z/IpSeA5TMdmjx/9yEc/6no+azs21jzE/sbHRp97/jns4Eml5GQvzh4THEW4/ylpKEkOAoRBrlx51rLMVquOgVbVDNcPjx8/"
        "I8tS4AcAVOQapqGZahUAGvVdABgplqPAsX3PNG1TrYYxFbiObZtcH3ZmIE5LGTM3BlA1nchNzCMaKG2LpVIcxwMlb9JweY6z"
        "LGtoaGhoaCgpNnfihOu6pGu63qgDQMd2EGisN+q6wJMWWqd/YkWBHkT5tKgoiq55AKyVWDMEszA9iCiBRwF8guPapFIiiDRC"
        "Fkm0+SPPPpvJZwHgwuMXSZmEVzzL1g0De2lRu+1G07EcMSXqhjGez7L5/BASA+l0Gn3ycKGASOS/+7f/drhYHB4eRuUhUIVM"
        "HPZwCaLoen6z2RR4DrNrAk0fOz6HD9ne/E6ytZ0AkIhWarrSaHUFjnUd07VVP8hh+45rq6YTCRyD9VImX2YgDhmOCf0QqEI+"
        "J7AUqysAsKUolmVh6ySpiPwgkCSp1W7LqVQqlSLwMieIyAdjIdHudI5MTExNTiyvrGFWxTLM0aMz9xeXmoqC+VHHjkjOPJlP"
        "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"
    ),
    "items_sheet": (
        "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"
    ),
    "hp_bars": (
        "iVBORw0KGgoAAAANSUhEUgAAAJwAAABcCAYAAACbUNz5AAAYGklEQVR42u1dXWgc57l+Zr4dj2a09mpXJZy0dmps40PQlXzl"
        "QomhcQ+htS1SbHqCTAgtaXIKOviid6EH05K7XAhUGqehxbQWqbGwke0aQ30KDoGTK/vKhAgpOLGapuFIsuzV7IxHM3MuZt5P"
        "73w7sz/6s+wzD4hd7e7M/nzPvP/f+2rbK98CRxD46Okx4bpe6lY+7y8jDH04TiMCANu2NMdpwLYt+VgCDUBk25am6wbq9Qeo"
        "VGtYXJgHgMi0ejWvsQQAMK1eeI2lCICW3AeAqFKtaXQy1/UAAEIYKPDkQlMJBwCGocN1PQhhIAh8CGHAqd8nYqBSrUVH+nfL"
        "11+du4sj/bvlLcfVubvwvYam6waEUQKASH2N+np6/urcXW1xYR6Vag2BvwxhlCTx8lAQcmujlEU2Lu2EMGAYOuxyHwxDhyEE"
        "fvnC9/DGufcBANt6shf4kesDAN47+Tr+669/AQD4XgP//OeXuceox785+GI06S9rAFCvP5DSsBWCwC9WdQOx1gu6iXC+H8oT"
        "q+QDDDjJwnPSPHJ9bOsxJMm29Rjy+b0njsGZnIgqVUsTKOHG5BX84Mc/ksdkkZSfv15/EFWqNc22LRimFat06MXKPy0Sjks1"
        "sp28xhLsch+c+n3YttWWJPzxmQuXpXRznEZ0eOhoyw9ExOXnXVyYh21b8L0GDNNCmFwUBTYfXAhlwW+zNlqe00AHJv9HZ8dG"
        "JYH2njiWeTL+nHo/C+pr1XOrx/36w79phYR7yghHJ11cmJdOwvC+A9EfPvlQSq73Tr6OX0xOyNcnHmrTeSrVGs6OjeLw0FEp"
        "/Z555jnyVHOPI/V5dmwUP/jxj+T77nxur9bOaSiwtW28TJVqGCZ/KFJttb0njgGTE9hpljHr1VELBBwAO82yPGjWq2NxYR4z"
        "Fy5Lmw0AjvTvxiWvgVoggACAbaEWCMyLIH4MAAJgNiElt/UWF+ajJNxS4DGhndOmIy3hVG1UIonm+yF0hAhSUsaUMThuU81c"
        "uCzJtdMs49Cu/bh5bwoA5H1OPn4sgBVisfv8MTDykk13Y/IKKtUaXQAav/W9hlYLhLwwHtrbCmZscDiNCyL2GHyvARYCg5/E"
        "cX0/hGHo0ITolaw1hIAfBDCEwD/+8XnEF/u1kVPwE8l0aNd+DA7skXaXiuGpJYzvj895+85nkowAcOqll3D7zmcdf7Ob96Yw"
        "LwL86vs/lKGYLCejwOYg7/d+c/BFjE/f0riguW/oCKHLuC4AlBKpsaKDE2ZS+IJ7no7TQI2d8ODbH+AggI/fegUH3/4A4/t7"
        "MTy1JEn38VuvALicItztO59hcGBP7hfiZKTjHKeBX3/4N4zkhFE6iesVWF/SqWYWqduHPbF2Cfxl1OsPYJf74Puh1JQlCjsQ"
        "yuUdqNcfyPAFLeriwrxUc4MDeySxiHhEMo6Db3+Amf3NOv+7dxbzCZfx2E6zjEMZ2Qm62tQY4FaH+pnzFnMrf/4seI0leI0l"
        "lMs74AcByuUdEIkD2uQ0DO87EAFxaml43wHcmLwCHjMb3ncgTRij1NGH++6dRYwy224E/W2PIQnIJSMAXDt/EYeHjsrPxgPM"
        "JJXbxfm2+qI9iebBtfMXMTiwB1fn7sq05fj0Lc0o74j9gSRLJcMiOkL86cxvIlrEJK2ES19+Ig36Uy+91CTBOD73l1P/fzsh"
        "pPo4f67VOT4aqGTaepNfTUMYJZleo89LoRq73NfkLYWhn+mwzIug2cvS1yZh+HtlenG6AT+I31doIYJIh9BC6LrR9tgtE4sz"
        "LQrkS/v/z++/K0NY185fxGsjpxD4y1oIXebhhTBQCgIfTlyp0STmqQrk0K79LcmWR6JuyJYlGW9nOBB9AGbr8yn1w6UcXUnb"
        "Hf7eIvM9VM84Nj7CJjK2I2n6PKLl95qHD8ECO0ILJVEzP0/WOZIQ0mbfrhDjEeYFKGqQUpnca6WQCJdwemLMaaoRfnXuburH"
        "jB2A7tApudaqmvhF4nsNbHcerfm8tUDAceKreNary9giPcb/ukHW8bVAdEy2rFDSZt2qn2G78wi+18hcC9f1oCOEU78fOfX7"
        "WFyYh++HKCXuatTOYH329J86ttvyVGu3BBxBP8Yw19b4zsKpl15qe/52HvN6gMyCTt5nMz7PenyfwYE9MtxFQf+J06OpENmf"
        "339XxukmTo9GV+fuaq7rocRTEXme3s17UxjZ9Z2UiuyWPGuRdvQFO4kJUZwwy2umsM2KtM7PC68f4kXo7H3Sn4e8/62Cj996"
        "BXtPEPFGU89d+vITjE/fgmn14vi3/hVvnFtx3mYuXMb45K3YS03qxzQAUasg6kcDlZbhjI0ASTdOtof2NsDLDyXMenXcvDeV"
        "KSmIgLSQBwHg7Q9WZS50goNvf4Bnk4v021Ot34dimthiJFM/I124atgKAaDHIbWmNaFUaKVai6060+rFzIXLqfgQr8olifHR"
        "QAUfDVRyHYLNAJUq5cWzKNXWzcWxkZLk20ZpU2zZzcTw1FLmBR2GvnQkyJ5jaxP5XgNa7Ru7AABH+nfLONyR/t04fvoUAMi4"
        "18hPf54iH4+nrdcPmhUW4Tna46dPyc+T2Aap8vbYO40dhold33nqFnor4XN/OWVf0zrNenUM7zsAqi6iMMnLJ1/VKtXaSuB3"
        "4u+farSRZcL1cGboaJRlkN+8NyVJt9HgX+Lq3F38Iak6+cGPf4Rr5y9ifPoWdppljC/E9kEs+UTXBF+LY7OWi2qzPPmNwgj6"
        "pcajteLah4MeL/GCObvcp/ECO+4FUmiAJ2c3E0f6d+d6pXa5D0HgI4jWFrbZjMX//yZ1ab0cpxHBaWglKimnoCll9UltUaqI"
        "p7a4yhtB/5q8V/XKH8Oc9EpVSaqmroj8NX8ZvExusyRwgThAT1KO4ox5IbZKtbYSFhHCkFl91/Xw76//hwYA3slXI9LJJGGu"
        "nb8obbqbyQKTTaeqqW5UzBjmcPPelBTPY7//LXi67RvP7IR48z9lGfx2dh4qmaIfocDmgnLl6p4XDt9rIJMVQhjQEcqcH9fJ"
        "dPvQ3pYb0V8N2T4aqAB35lLhDRUrG7KN3KutwJaFputG826UwF9GEPhx4ZwQsMt9GtfH23oMzFy43JQ/42K1W6jHznp1eaWQ"
        "aCYV77pebK89prBMgdZol+rLlXCGoSPwQwSBj6tzd+WCUyDvHfb623c+i//Ie/H7O/6AY5hLSTY1JXXt/MVM6duXODut7LW8"
        "WGERLlmbV92qqqeVSs0kXFxiDgA6hFGCHwRYXJjXXhs5RXtUo3eGjmNk4qxUr28OvpiKl3Uj2W5e/58U2UYmzkrVnZQtA5CF"
        "odJRUN9ncGAP0KFK3Yzwx9NGtDybm4QFr85uhdxNhoG/jMBfRk+PKXt7GELAtHq1LLeXx87GMNdWxapXBtlsFJ3m57VtC8Io"
        "QS2HL/DkQc8yzEmy1esPpK3kBwGEUaLORrll0lzy8FQYvyqyyMh3afHzVqo1GKYF1/XWpewo60r9vLAHu7a5V2uzN+mVxYV5"
        "lMs7YAgBWL1yU43XWEJPjwnT6sXtO5/hzcEXpSo7fvoUjrNzTJwexej16ysEVKo9KGV1aNd+jP3+t6n3/8nzL8g43ORX06jX"
        "H8jPc+hb+9r+EN14qgXpVkc2WsvVmFFNhLPLfbI4Wwhdbt23y30I/GV4jSVc+vITjcqLJ/7+Kf733PsyDfbI9TH8szdQy0kx"
        "qfsUqCyZHITx6VuY+Pun8jHT6u2oGpZ+hNttvnAneyoKZDh2hDtzuWv60N6Gil2TeW1V+wmj1F2TjhA6TKsXhmmBNQ5MebA3"
        "Jq80kUOtZZsXgSzVbrVpRAgjlrQb9eMVaKkyxzDX8e9FnRZ4uEzd5JQbFmkFIhlJn6yd+XwnvopDu/bj6txdbHceYXBgT+5O"
        "K5kBMUroc8INIR1lJnhVbjebtJ9EqGVFvIK3lRTLw7wI4DiNlEN3pH+33GGnmmuZzWxawTB0uZ2fiu3ozXw/xMv/sic6c/u/"
        "JbPHjr8m7TlgJV1F0nDi9CjGp2+hUq3JnUB80wUAueO/wNYCaSm18RDt2nJdT6M2D5SOXFUwKiaFKYlGPeQARKS/W4G80MND"
        "R/HyyVclqTipKTSzET8S732xnp7v0wreq4VviK8FAg/tbVKNqj39TKtX+gBEvFURjiSQ63rSxqLWW0f6d4M7EKTf1dZcRDoK"
        "6PLnsradOev6E7L3KvjUgR2VrUbV52jdDw8dhWn1alQIEgsRE079fveEoy44KTUrBIRhwga0q3N3ce38xVRl2jtDK0GTw0NH"
        "U4Hd0y/+W7GgTwkoDTlz4bJs+8Dbe9nlvrQN1663F4EaN5PD4Lqe3NCrttCnNBiHmknI6w+yGf1CioY46/Ob/eT5FygNqZFd"
        "77JWXWQq6Vlk84NAliYZhi7/iGw9PSaEMOC6nqyhM0wLQbQSNqlUa5pp9Wq07Y2XN2X18eUkzOsbvBHIct0LdP+bkfdbLu9A"
        "ubxDpkJ5RXncgzDLExVChiV8P4TrerIsiB7j7enpNUIY8BpLWFyYl7qbdoO1IhB/jKe2OAGLHnBbS7rx/+kxNc9OgowLM6lS"
        "6UFqSChYNQVnqVO/nzohDwBzZ4JNk0GrQSAFng7QEJdy0jFJBck22T2JQ7bLVCQZIGvlok5JdHXuLhYX5iXzWdtUGSSk19H/"
        "dJ95q6kWq8XyPlY0rUGlWtPIXssLZRHhmrxUIltc+btSYs4dhPEz76Y6k7eyw/gkGsO0MPvFTMs+Jlxkvzn4Iia/mtaEUYLv"
        "NbTkHEVT6a1Bulgoed018ymp0o1ia8IoxWVKiZQjm8xjrb1Uj0W1xQA5iSa+EkwrlcrqxCut1x9Etm2lvmAQ5aeAyVvOQ6tj"
        "C7SHIQTC0Jd97YJIB7wGjA5HIuWmtrKmClI7TWGUIq76uGpUN0onKjXlLieI2onsRBXLVvk0DafA4wO32el/GgJIE4u6Ily8"
        "l2FZOg9+EKTGV/peA7/6/g+jrOFuWSr1xuQVDP/sDSmhxn/3Xmr8Uat4HFepnPAFHh9kuIxV8XAHs106Um8lOoVRkif2/TB1"
        "sqyYWVYMbebCZThOPCOr21gPqVT6PAXZto5aJZOLzDD6a2vDNTFYGezAK0Jc14fXaDRJszz7S+1M6TiNjps+q8cCcRajIN3W"
        "AGlBTsBOJFxmWISLymRAbnR2bDR3+Jo6xI0PDFGHtmUNclMfU4eN0GO//vBvhYe6hYjGJV7H7m2l8mwu0aiSQx3udmPyiiwr"
        "ageeS00GtLUd7gbEm2rGfv/bpuFu3brhBdZZnSYza7Nsu05s7Mx9qSK9ZzPKcgqIFK0w69Wh5lKP9O/GTapBC5CabKMeq1aW"
        "UI1Vgcco4VbCYyteqhaip8dqGfiVhOO6Nwx9GMKggyJhlLRKtaYBiPjC8+FurbDTLMe5VNaQplPsNMty/BJ5u1QVzEESUlYd"
        "FxJwQ0FzJmjaDEk9Cp9RRIGH1IhbQZQMd6Pt+TScwnEauHTuj5HabZKjm27ba9kncPPeFB7a2/DLF76HvSeOPTGTZp5m8E1T"
        "tB7UJcG2LY32OBDhuNMobThFjWL2i5nUNMGRn/4cs15d9tDlhMsbGvLxW69g5sJljF6/nntsK3LyDpiVag2zX8zkhmNUD7nA"
        "xiCvljGph9NI09BwN9JKFPkokYOg2mt8UQ8PHcXsyVdTw932njjWVTNmroJXM9ztIZCZOms1KK3A+kMtlFUu8ohnlXhjmzD0"
        "IVDKHu52pH93Smwmz6fSVp2QjdrGjyK7GXUW6Hl1PyTfesaHu2WJ+QIbC74G9NsrWisan76lUbCfzxGTXczPjo2mUk403I22"
        "51FLhoNvf9BVi9VO522pr6OWAnzPJA3rNUwrNdwNWClxbtcuqsD6hEYoamDbFnTdwJ/O/EaOmk8GOqcmRJPZViJjTlVT5AHW"
        "EruLgrEHsboOl+0IqvYdo+FuqsNRCwRm2a4u1aZol0IrGhmuDdzWzxruRmvBf2eSbqHno2SYFuA0UkTLMr5Vm20jeqyppGu3"
        "Ez7LdmtHqCdlROSWJRxKKxvWWwTuKSWa+AWabVswTCsd+M3a3EKYuXAZzzKSdUK2bgiZJQ07Cafwi6OjoLBuFqxZA+JQh4VK"
        "MjOVJN3Mhcu4xrhy6dwfI0pV0nA3ALFKVb3TVuGFbruUrwUk4VpJulYTBQusP3ipGmFxYT4ejvzXv8BxGhjedwBvnDua6ox1"
        "6WdvxNd7YvO0TIqrjWk2gmxZ55QtuBjZ7iubsDnZeGFggY1B4C/D9xrxPFTdQKVaQ6VaS6nXq3N3m4SA4zQiw7Sg+14jNZCr"
        "VVfLjR7sppKOu9pEegomcpvzketjcGBPkWfdJKfBMC0ILR6r4LpevAc13osM2qWXMdwNAFDSdQO+15ADVkmaqF0taRDI7WQI"
        "yHpMn2mHrOFuHNSFk64qr7EEo6iX23AJR6QzkrCHHyRFH1oYSznWX4ZBC/zlJHnvA+PTt7Tx6Vtky2lnho5GKU+QJs/cmwLY"
        "5Jn19FjVduzU4ZyGu51hccIbk1dk3I26cRbFmRuPMPThuyt7l4l4cYI+bGlbh6Efq1QgTkMku6M0Uk18KIc6GWYtg0DWAjWd"
        "ouuGbIwoilb4Gw7DtOReF+qw4LqeDDe1ndNgmBa2O48wL5AYgZYkGbBSDVCp1nCof3fKgaBBbOsxcogPdwOAQVQymxWTTUCB"
        "aLW2fr1btBZoDosYQsQSzrYQRCvds8hjzYt0GKaFUuAv476hg/W1UYe7YXjfgejrr7+QYpJ3tbx5byq265TpM2sZ7kbnVYe7"
        "7XxubyqwS01T5BcqyLbxEo79xnx2VgcZnAiAlrlrSwhDNrNRJUteVcZqVCyXao9LRRfYXKQIF0JPNa4Rwkg1Cyb7ae+JY5j1"
        "6k123Wo7hPPwB52X+sdyJ6HAk49SXtNB6gfnul7TcLeZC5dTXS1puBuRTg2bkIrNit/RvCYqfeLnVXdvbXceNQV+CzxhhGuK"
        "s7AJ0QQ+3A0A/vz+uxGVolC1J4+XZU2EySKbOtxtcGBP09C4X0y+Ctu24ioRr46yUYQ+nhqVmiKeMtyNDEavsdQkeUgVSifi"
        "zmdrGu6mejmO04innBTD3Z58wgWBn+oB19NjxrMYlOFurutBGCUZZ+l0uFsW0doNd+PEs8t9si6+k1YCBba4SlXVJ+20yRvu"
        "5jiNiA93A+I02Bll2Mfo9es4tGs/bkOpa7szl1K/FPogG/GZZ55LNSl06vdRqdag6wYMo1QUUD7hyG3Xldf+gZLnfOPNpXN/"
        "TO2Qfz4pW1clHqlcjpn6V/I4dUc/T8YbQiCELj8X3e/mtsDawUcmyBkMrMuW78WNi77++gv5umvnL8oOWrnR2bwFIjvKtuOu"
        "5YYQmW1QuU2nko4Ghbz8zeebVHJexUcWceh+p7cF1gdENKGFcvtfvf5AlocNf/P5tFCJO2hFtm1p3Q8GSTpQGiJWcUQ2vqOq"
        "1fxMGu5GXqk63C2rg2W8CSOEMEoI/TBX+hbYeAR+mOqW5Loe/CDA8L4DqWiDOtytXN6h1esPVjfcjUpUErUaJe0gsLgwj+F9"
        "B+Rwt0euj/dOvt403E0dAsY3YbRL/hYtUx+zSk1arlJ7B6+xBNu2MP6797LWVePmV6Va617XuK6X6hlHZEvEbLqkKUfNEg4P"
        "HYXvNahSpW3YQ9cNCC2E0JKrrLjd9FtfaTReqdZkpS8VXB4eOkpt3jhP4Lpe97O2DCHUWV88XNHU+CaLaCoZ5c4fp10jmkbG"
        "/eJ2c2+RWiuukXhIy7R6NWr3QKTzGkurGO4WBDCtXilOqclwpVpDT4/ZlAbbe+IY3lGkGpeCv/r+Dws99RRA3bVFnivXWpVq"
        "rXsbTk+M99iAXEYIXXY8p8Q/7zT+ztDxiDckzBprVOy6erKQtWbUzIaTiw93o3jqqkpkKfhK4QYhjNTEOHqzvF1UWU1p8tRt"
        "ga0HLjRovQYH9mB8+pYs8/f9MMWLSrW2+gG9XNqpMS7qUtnTY6Knx8TeE8e6GhFZSLutL93UTvWdCAki3qpUqhqQVcMmNMQ3"
        "EalRMdzt6Yc63C0v2L4hhKNRlrwoQFGvfFBb1m2BLQyeDaJG0pTyVM0trgl1rEKlqgTjBKTnaAQObwugtAjQ2twW2OIgocK9"
        "UL6JSRVM9P+67quLTxpPhY6l28oMJroyhDDW4T0KPA6EWJkMvqLBDOkococyD6X1+BBZRKAYHY0r5yXrrdCOkEUi/vGCMgjx"
        "WPo45EGpK9Pqbbtz7v8AJouZ1S95zjkAAAAASUVORK5CYII="
    ),
    "b_wood": (
        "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"
        "f8gW/z/r3wFPUYAVyd622AAAAABJRU5ErkJggg=="
    ),
}


if __name__ == "__main__":
    asyncio.run(main())
