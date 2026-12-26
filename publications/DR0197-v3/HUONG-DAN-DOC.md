# Đọc Nullivance từ đầu: một kết luận cần giữ lại bao nhiêu thông tin?

[Bài trên alphaXiv](https://www.alphaxiv.org/abs/2612.nullivance-logic-threshold-certificatesv3) · [PDF 28 trang](https://www.alphaxiv.org/abs/2612.nullivance-logic-threshold-certificatesv3.pdf) · [Mã Lean tại mốc nghiên cứu](https://github.com/lamtung0487-droid/nullivance-logic/tree/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c) · [Ba báo cáo nền tảng](https://zenodo.org/records/24058589)

## Một công tắc, ba câu hỏi

Đọc trang 1–5 trước. Gọi p là “công tắc bật”. Có hai bản ghi, một ủng hộ hoàn toàn và một phản đối hoàn toàn. Trước khi tính toán phải biết mỗi dòng là gì.

1. Hai nguồn bằng chứng được ghi nhận đồng thời. Nếu quy ước của ta giữ cả hai ở mức tối đa, cặp điểm là (1,1). Ta có cả ủng hộ lẫn phản đối p. Điều đó không chứng minh được một khẳng định tùy ý, chẳng hạn “pin dự phòng đã đầy”.
2. Hai khả năng thay thế nhau. Trạng thái thật có thể là (1,0) hoặc (0,1). Không trạng thái nào trong hai trạng thái này có cả hai kênh đạt ngưỡng 0,5. Nhưng ở mỗi trạng thái ít nhất một kênh đạt. Vì thế p HOẶC phủ định p luôn đủ ủng hộ trên tập này.
3. Hai phép đo chính xác bắt buộc của cùng một trạng thái. Không cặp số nào vừa bằng (1,0) vừa bằng (0,1). Dữ liệu không có nghiệm. Ta cần kiểm tra phép đo và giả thiết “cùng trạng thái”.

Không có thuật toán nào đọc riêng hai dòng mà tự suy ra người đo định dùng cách hiểu nào.

## Vì sao có con số bốn?

Hai kênh liên tục là mức ủng hộ t và mức phản đối f. Chúng không phải hai xác suất có tổng bằng 1. Chẳng hạn t = 0,8 và f = 0,7 là hợp lệ.

| t đạt ngưỡng? | f đạt ngưỡng? | Giá trị | Không nên suy ra |
|---|---|---|---|
| Không | Không | N — chưa bên nào đạt | Mệnh đề đã bị bác bỏ |
| Có | Không | T — chỉ thuận | Không hề có bằng chứng nghịch |
| Không | Có | F — chỉ nghịch | Mọi nguồn đều phản đối |
| Có | Có | B — cả hai | Mọi kết luận đều đúng |

Đó là **bốn giá trị**. Bốn **dấu kiểm tra** lại là t đạt, t chưa đạt, f đạt, f chưa đạt. “Không đủ thuận” không đồng nghĩa “đủ nghịch”. Không có bốn kênh chân trị độc lập trong định nghĩa Lean hiện hành.

Ở tầng sinh vô hướng còn có **bốn số ẩn**: cường độ và cấu trúc của mỗi phía. Một phía tạo ra giá trị quan sát bằng cường độ nhân độ ổn định. Khi cường độ bằng 0, hai cấu trúc khác nhau có thể cho cùng số 0. Đây là lý do chưa thể đánh đồng “đo được 0” với “không có cấu trúc”. Phép đo bổ sung ở trang 11 chỉ có tác dụng theo đúng điều kiện can thiệp được mô tả.

## Nhận biết không chỉ là phân loại

Đọc trang 10–14. Khi hỏi “trạng thái có thuộc tính P hay không?”, hãy liệt kê về mặt toán học tất cả trạng thái có thể sinh ra dữ liệu đang thấy. Có bốn kết quả:

- Có nghiệm và mọi nghiệm đều có P: xác nhận.
- Có nghiệm nhưng không nghiệm nào có P: bác bỏ.
- Có nghiệm có P và nghiệm không có P: chưa phân định.
- Không có nghiệm: dữ liệu không tương thích với mô hình.

“Chưa phân định” có thể do **hai trạng thái** còn phù hợp. Giá trị B ở bảng trên là **một trạng thái** có cả hai kênh đạt. Cũng không được hiểu “chưa phân định” là cứ chờ thêm thì sẽ rõ: các khoảng [0,1], [0,1/2], [0,1/3], … thu về 0, nhưng sau bất kỳ số bước hữu hạn nào vẫn còn số dương phù hợp.

## Kết quả chính về việc bỏ bớt dữ liệu

Đọc trang 7–9 và 15–18. Trong cách hiểu “hai khả năng” ở trên, nếu chỉ ghi mỗi kênh nằm trong [0,1] thì bảng tóm tắt cho phép thêm (0,0). Tại điểm ấy, cả p lẫn phủ định p đều thiếu ủng hộ. Ta vừa làm mất một bảo đảm.

Khi cố định ngưỡng, tập nguyên tử hữu hạn và tập trạng thái khả thi khác rỗng, ta có một phép thử chính xác cho toàn bộ công thức mệnh đề đang xét. Mã hóa mọi kênh thành bit đạt/chưa đạt. Cần tìm trong dữ liệu một trạng thái có mẫu bit như góc dưới của hộp và một trạng thái có mẫu bit như góc trên. Không bắt buộc hai trạng thái đó trùng đúng tọa độ thực của hai góc. Khi không tìm được mẫu trong bảng hữu hạn hợp lệ, chương trình dựng công thức làm lộ sự khác biệt.

Nếu các dòng là ràng buộc đồng thời, ta lấy **giao**, không lấy hộp bao của các khả năng. Hai khoảng [10,35] và [60,80] không giao nhau. Trong ví dụ trang 16, chương trình chỉ ra đúng byte 5 chứa 60 và byte 7 chứa 35. Theo phép đếm trong bài, công việc này tốn 42 đơn vị; không phải 42 mili giây.

## Bộ nhớ nào đủ?

Ở trang 18, dòng đầu giới hạn mức thuận vào [40,60]. Dòng thứ hai có thể là [30,80] hoặc [35,80]. Cả hai đều giữ nguyên giao và giữ nguyên dòng làm chứng. Ta có thể tiếp tục tính từ cùng bản lưu nhưng không thể biết dòng thứ hai ban đầu thuộc loại nào. Để trả lời câu hỏi lịch sử phải đối chiếu bản gốc độc lập. Hai bản giống nhau cũng chưa chứng minh bản gốc đáng tin.

## Đọc tiếp và tự kiểm tra

- Trang 6 và 19: miền lượng từ hữu hạn, trở ngại với cận trên không đạt và giới hạn của chứng nhận replay.
- Trang 20–24: ví dụ Lean, công trình liên quan, kiểm tra hữu hạn độc lập và cách chạy.
- Trang 25–28: tra theo 197 bản ghi thiết kế. Đây không phải 197 định lý mới.
- [Gói bằng chứng](https://github.com/lamtung0487-droid/nullivance-logic/tree/5d5b735b8ad399bb55355f356af332278e081cbf/publications/DR0197-v2) được dùng chung vì v3 mở rộng diễn giải, không đổi mã đã kiểm. Để chạy ví dụ in trong v3, dùng PrintedExamples.lean trong gói tài liệu kèm theo.

Đây là kết quả logic và thuật toán trong mô hình đã định nghĩa. Bài không chứng minh hệ thống đã có nhận thức, robot sẽ an toàn, hoặc mọi bài toán lượng từ vô hạn đều đã giải được.
