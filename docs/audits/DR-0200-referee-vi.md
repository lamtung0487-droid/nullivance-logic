# Tự phản biện DR-0200 và mức sẵn sàng của chuyên khảo

**Khuyến nghị: sửa lớn trước khi gửi.** Không phải thư chấp nhận, phản biện
bên ngoài hoặc chứng nhận quyền ưu tiên. Phạm vi là ba mô-đun mới và
[phát biểu DR-0200](../decisions/DR-0200-coupled-steering.md), đối chiếu
với DR-0198–0199, § về thí nghiệm thích nghi của chuyên khảo R2 và một số
tiền lệ. Không phải tái thẩm định từng định lý của toàn bộ kho.

## Điều đứng vững

- Định lượng hai chiều, không chỉ biểu diễn một chiến lược. Mọi cây có thể
  dừng sớm. Phép đọc trực tiếp α và Θ đều được xét. Ngay cả khi được tự
  chọn số bước dựa vào nhiễu, đối thủ vẫn dùng được đường phản hồi chung.
- Cặp kết quả có giá trị nhất là `exact_budget` và `strong_iff`. Chúng có
  cùng thiết bị, cùng miền, cùng nhiễu. Khác biệt nằm ở yêu cầu giữ những
  phân biệt nào. Phản ví dụ bão hòa xuất phát từ cùng một lịch sử hợp lệ,
  không so hai đường mà người quan sát đã phân biệt từ trước.
- Không phát hiện sai bước toán trong các phát biểu đã khoanh. Tiêu chuẩn
  cục bộ cho phép nhập trạng thái nếu dữ liệu đã tách nhãn là đúng; việc
  đòi chuyển trạng thái đơn ánh ở mọi nơi là quá mạnh. Từng cặp có hành động
  riêng không đồng nghĩa có một hành động chung. Điểm này nhất quán với
  Mệnh đề 6f của R2. Có thể tái lập kiểm tra theo §5 DR-0200.

## Những phản bác chưa loại được

1. **Tính đặc thù của Nullivance.** Trên miền đã chọn, Q rút về x = 0.
   Thay tên Q bằng bài toán phân biệt biên độ bằng không cho cùng chứng minh
   sau bổ đề `original`. Chưa chứng minh rằng cấu trúc FOUR hoặc toàn bộ
   ngữ nghĩa sinh là cần thiết. Nên trình bày như một ứng dụng của mô hình
   nhận biết, không suy ra tính ưu việt của logic.
2. **Tương tác có thật, nhưng miền hẹp.** Cả hai đầu ra phụ thuộc a và θ,
   song luôn nằm trên đường θ′ = 1/4 − α′. Tiên nghiệm nằm trên hai đoạn
   thẳng và một điểm mỗi hướng. Sau chuyển đúng, bài toán còn một biến.
   Không được gọi là nghiệm tổng quát cho hệ hai chiều. Hành động listen
   khả dụng là một giả thiết quan trọng. Nếu bỏ nó, dưới δ ≤ 2ε cả đọc ngay
   lẫn hai xung mở đầu đều bị loại bởi các nhân chứng hiện có (hệ quả trên
   giấy, chưa có định lý riêng về thiết bị cắt giảm).
3. **Bảo toàn đến lúc nào?** `Retains` kiểm trước đọc cuối và có tính đến
   lịch sử. Không thể quảng bá là khôi phục mẫu từ dữ liệu đo, hay bảo toàn
   sau khi đọc. `Strong` có thể đúng nhờ đọc trực tiếp không cần dẫn. Kết
   quả có nội dung nhất là miền trung gian, nơi mọi chiến lược đúng buộc
   phải nhập ít nhất hai mẫu cùng nhãn.
4. **Độ sâu lý thuyết.** `guide_iff` tách bước cuối trong đệ quy thắng của
   DR-0198; `Intact` là hệ quả bắt buộc của thắng. Không nên coi cách viết
   lại này là thuật toán giải trò chơi liên tục. Công thức ngân sách của họ
   cụ thể đến từ phép nhân đôi có bão hòa, không phải định luật khuếch đại
   phổ quát. Chưa xử lý sai số trong chuyển trạng thái hoặc sai mô hình.
5. **Chưa chứng minh tính mới.** [van den Bos & Vaandrager, 2019](https://arxiv.org/abs/1907.11034)
   đã nghiên cứu sinh kiểm thử thích nghi để nhận diện trạng thái khi có
   đối kháng trên hệ chuyển có đầu vào và đầu ra. [Raimondo và cộng sự,
   Automatica 74, 2016](https://doi.org/10.1016/j.automatica.2016.07.033)
   đã thiết kế đầu vào vòng kín cho chẩn đoán bảo đảm dưới bất định tập hợp.
   DR-0200 xét nhãn gốc nhị phân, xung cộng/trừ bão hòa và chi phí lượt đo,
   với chứng minh Lean riêng. So sánh có mục tiêu ở mức tóm tắt và thông tin
   bài báo, chưa phải tra cứu có hệ thống hoặc chứng minh không có kết quả
   tương đương. Không nhận ưu tiên cho nhận biết chủ động, cây thích nghi,
   tập khả thi hay tách khoảng nhiễu.

## Trước khi gửi

- Tách bài về chứng nhận ngưỡng DR-0197 khỏi bài về điều khiển nhận biết.
  Theo README cục bộ, Zenodo DR0149-r3 và bài DR-0197 là các mốc trước.
  README của R2 ghi đây là bản thảo phản biện, nguồn nền 0fc2734 và phần
  bổ sung riêng. Không gán kết quả DR-0200 cho các bản ấy. Không xác nhận
  được trạng thái biên tập trực tuyến trong lần này.
- Đưa bảng ba miền, chứng minh cận dưới, định nghĩa Retains và phản ví dụ
  bão hòa vào cùng một bản thảo có nguồn khớp. Mời người ngoài chạy lại từ
  gói sạch và so sánh với các kết quả gần nhất về điều khiển phân biệt.
- Hướng DR-0201: cho hai tọa độ còn độc lập sau xung, nhiễu có thể làm sai
  bước chuyển. Tìm điều kiện đủ bền vững hoặc phản ví dụ cho quy luật nhân
  đôi. Không dùng đánh giá này làm bằng chứng cho hướng chưa chứng minh.
