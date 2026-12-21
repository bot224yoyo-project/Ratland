# Ratland

Trình phát nhạc NCS hoài niệm: bấm nút loa để phát ngẫu nhiên một bài, có danh sách chọn bài, nhiều phong cách giao diện, cài được thành ứng dụng (PWA).

## Nghe nền ổn định bằng file mp3

Mặc định nhạc phát qua YouTube nhúng. Để nghe nền ổn định hơn (đổi tab, tắt màn hình), đặt file mp3 vào thư mục `audio/`, đặt tên theo ID YouTube của bài rồi liệt kê trong `audio/index.json`:

```json
["3nQNiWdeH2Q.mp3", "TW9d8vYrVFQ.mp3"]
```

Bài nào có file thì phát bằng thẻ `<audio>`, bài còn lại vẫn phát bằng YouTube. ID của từng bài nằm trong mảng `TRACKS` ở `index.html`. Hãy chắc chắn bạn có quyền sử dụng và lưu trữ các file nhạc này theo giấy phép NCS.
