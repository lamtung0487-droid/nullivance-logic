# R3 và bài V — Hồ sơ phản biện kỹ thuật trước công bố

Phiên bản RC1, 26.12.2026 • Trinh Tung Lam • Lean 4.32.1 • [mã nguồn cố định](https://github.com/lamtung0487-droid/nullivance-logic/tree/55bc55003e7e7aa652fbe6ceb21f2c67f5b55e1a).

Phạm vi là bản thảo nền tảng tiếng Việt và bài động lực tiếng Anh. Đây là tự kiểm tra có AI hỗ trợ, không phải quyết định chấp nhận của hội đồng hay xác nhận độc lập của tạp chí. Chuyên khảo tổng hợp chọn lọc, không chép lại tất cả định lý của 201 bản ghi. Phân biệt ba việc: nhân Lean kiểm tra phát biểu hình thức; người đọc kiểm tra cầu nối từ lời văn đến định nghĩa; so sánh văn liệu đánh giá mức đóng góp. Không việc nào thay hai việc còn lại.

## 1. Phát hiện và xử lý

| Nguy cơ khi đọc | Sửa và cách thử |
|---|---|
| Nhầm bốn dấu với bốn kênh hoặc coi sự im lặng là cấu trúc ẩn | R3 §§01–09 tách hai mức, bốn câu hỏi, bốn giá trị sau chiếu, trạng thái sinh và Q. Ví dụ cùng ảnh khác Q bác bỏ giải mã thụ động tổng quát. |
| Suy từ đóng một vết phát lại sang vô nghiệm của mọi nhánh nền | §15 giới hạn kết quả vào chữ ký và nhánh hợp lệ. L38 là phản ví dụ thật, không phủ định L37. §06 không hứa xuất cây chứng minh từ đẳng trị hai quan hệ quy nạp. |
| Nhận tính mới của nguyên lý đã biết | R3 §§18–19, G và V §7 phân biệt FOUR, logic hai chiều, lát cắt, tính quan sát được và cây phân biệt với bài toán cụ thể. Không nhận quyền ưu tiên cho các khung chung. |
| Nhầm biết nhãn với giữ mọi mẫu hoặc dựng lại trạng thái | R3 §§13a–13e, 23, 26; V §§1, 4, 6.3 nêu rõ thời điểm kiểm tra va chạm. Hai điểm cùng nhãn có thể nhập một mà phân loại vẫn đúng. Giữ khác biệt dọc một lịch sử không đồng nghĩa lịch sử tự xác định duy nhất điểm gốc. |
| Ngụ ý động lực cơ sở luôn bất khả nghịch | Sửa tên bài V. Không có nút đặt lại; riêng phép khuếch đại và hoán vị danh định đảo được. Ma trận trộn khả nghịch trên không gian tuyến tính không có nghĩa ảnh của hình vuông bằng cả hình vuông. |
| Nói quá về phép trộn | V §5 và R3 §§26–28: cận trong cần khi ρ ≥ w/2, cận ngoài đủ. Phản ví dụ hai lượt cho thấy thất bại ở cận ngoài không bác bỏ chiến lược trộn. |
| Chỉ chứng minh tồn tại mà in một cây chưa đối chiếu | PrintedPolicy.lean tách kiểm tra hai ngưỡng, đồng nhất cây với chiến lược của thư viện và chuyển tính đúng sang thiết bị trộn; MixedGap.lean kiểm tra riêng phản ví dụ. |
| Nhầm chưa có bộ quét gọn với bất khả quyết | Phụ lục I và V §7 cho lập luận trên giấy bằng khử lượng từ ở chân trời cố định. Không suy ra cận dừng chung, chi phí đa thức hay thủ tục Lean cho phép trộn. |
| Dẫn mã nội bộ thay tài liệu | Đưa bản đồ quyết định thiết kế vào A, tra cứu định lý ở C–E, H. Số trong ngoặc vuông trỏ tới tài liệu; L/M chỉ tra tên. Bản lưu cũ và mã hiện dùng là hai đối tượng khác nhau. |

## 2. Ma trận kiểm chứng R3

Số trang tính cả trang đầu. Mỗi mã L/M chỉ đúng một tên trong phụ lục và một cặp kiểm tra kiểu/phụ thuộc trong FoundationProfile.log hoặc DynamicIndex.log. Cột cuối nêu điều cần đọc cùng phát biểu; không coi ví dụ hay diễn giải văn liệu là kết luận Lean.

| Trang / phát biểu | Đối chiếu | Điểm cần giữ khi trích dẫn |
|---|---|---|
| 4–7, ĐL 1 | L01–03, L05–09, L14–17, L60 | Chiếu hai tọa độ ở cùng ngưỡng; chỉ các phép nối đã nêu. Phân biệt ngưỡng cố định và hệ quả trên mọi ngưỡng. |
| 8–9, MĐ 2 | L04, L11–13, L61–62 | Phép đồng thuận lấy min từng phía. Loại phép nối theo mức thuận không cho bảo toàn toàn cặp. |
| 10–11, ĐL 3 | L20–26, L31, L79 | Phủ toàn miền ảnh không cho đơn ánh. Giải mã tương đương hằng trên mỗi lớp cùng quan sát; xác nhận dữ liệu cần có mẫu. |
| 12–13, BĐ 4, ĐL 5 | L52–56, L59 | Hồ sơ công thức quy về hồ sơ nguyên tử. Phân tách cần ngưỡng trong (x,y]; biểu diễn bằng supremum ở G là diễn giải. |
| 14–16, ĐL 6, 6a, MĐ A/B | L20–26, L52, L57–58, L66–67, L69, L79, L82 | Khác định giá và khác nguồn là hai vấn đề. Giữ giả thiết thay được riêng nguyên tử; không áp dụng bừa cho các nguồn bị ràng buộc. |
| 17–19, ĐL 6b | L27–30, L68–73 | Trên hai bản sao, xác định Q chỉ cần thớ trung tính đơn điểm. Xác định nguồn cần đơn ánh toàn cục. Khung gấp phân tách hai yêu cầu. |
| 20–21, ĐL 6c, HQ 6d, MĐ 6e | L74–75, L83–84 | Nhiễu hộp đóng, dữ liệu thực, dấu > 2ε nghiêm ngặt; bằng nhau thì có trung điểm chung. Cam kết biên trên miền hạn chế chỉ là điều kiện đủ. |
| 22, MĐ 6f | L76–78 | Từng cặp có phép thử riêng; không có cây chung trong ví dụ xóa. Không gán kết quả về mọi cây thích nghi cho Sontag. |
| 23–24, dữ liệu và vô hạn | L31–40, L63 | Phân biệt đúng đắn với đầy đủ; chạm ngưỡng, biết chu kỳ và có cận chu kỳ là những giả thiết khác nhau. |
| 25–26, ĐL 7, MĐ 7a | L41–44, L80–81 | Hữu hạn là số nguyên tử, không phải số định giá. Cần hai mẫu bit, không nhất thiết hai góc thực. Ví dụ đuôi bằng 0 bác bỏ một nhân chứng chung trên vô hạn nguyên tử. |
| 27–29, lưu trữ và so sánh | L10, L14–16, L41–42, L45–51, L64–65 | Tóm tắt đủ tiếp tục chưa đủ khôi phục lịch sử. Đối chiếu byte giả định có bản riêng; không xác thực xuất xứ. So sánh Egli–Milner là lập luận trên giấy. |
| 30–38, động lực | M01–40 và hai bổ sung | Xem ma trận dưới. Biểu diễn bằng tập cặp và khử lượng từ ở trang 47 là lập luận toán học, không phải chương trình trong kho. |

## 3. Article V — đối chiếu từng kết quả

Các mã M là hàng của bảng H, trang 46 trong R3. Tên đầy đủ và lượng từ ở DynamicIndex.log; mã trong thư viện có tiền tố Nullivance.Recognition.Destructive. Các số thứ tự định lý của V độc lập với R3.

| Bài V / R3 | Hình thức hóa | Thử bác bỏ và kết luận còn giữ được |
|---|---|---|
| §§1–2 / §§20,24 | M10–11, M25–26, M34, M36 | Cố định phía thuận; hai biến độc lập chỉ trên hình vuông trạng thái. Khi δ = C, miền đầu chỉ còn bốn điểm. Không dùng lập luận diện tích để suy kết quả ngân sách. |
| Bổ đề 1 / §25 | M27–31 | H là đường đối thủ hợp lệ, không còn là cận dưới tổng quát sau khi H=L. Đi theo chỉ số gốc qua các lần đổi cổng. |
| ĐL 2 / §25 | M12, M32–33 | Nếu không có chỉ số rõ thì cả ba mẫu cùng trả lời; nếu chỉ có một, giữ cặp trùng cổng. Cả k=0,1 đều thất bại. Hai lần rõ đủ, chỉ số bắt đầu từ 0. |
| Sau ĐL 2 | M13–14, M16, M39–40 | Khi ρ>0, kiểm trước ceil(C/ρ); khi ρ=0, tồn tại ngân sách iff 2ε<C. Quét hữu tỉ giả định tham số hợp lệ. Số lượt quét không phải chi phí bit. |
| ĐL 3 / §26 | M15, M34–35 | Với δ<C và ρ>0 dùng hai giá trị max(δ,C−ρ), C ở phía chưa đọc. Với δ=C và có hai chỉ số rõ, hai chỉ số đầu đã rõ. Không bỏ qua lần chuyển cuối. |
| §5, ĐL 4 / §26 | M17–21, M24, M36–38 | Cố định hành động và trạng thái khi so sánh tập bước tiếp. Độ lệch tối đa wC. Không lấy bán kính trong bằng 0 thay bán kính âm. |
| §5, ví dụ hai lượt / §28 | MixedGap.lean, Gap.not_necessary | δ=C=1/2, ε=0, ρ=1/8, w=1/4. Phép thử ngoài thất bại nhưng sau b=1/2, hai miền đọc tiếp cách nhau 1/8. Kết luận chỉ về thắng thường. |
| §5, ví dụ bốn lượt / §27 | M22–23; Review.cuts, printed_eq, printed_wins | δ=ε=1/16, ρ=1/64, w=1/128. Cận trong loại 3 lượt, ngoài cho 4. Hai ngưỡng chỉ dùng khi ra quyết định trên phản hồi thứ ba, thứ tư. Không bảo toàn mạnh với bất kỳ k hữu hạn. |
| §6.1 / §21 | M01–03 | Tín hiệu định lớp trước khi xóa, 2ε<δ và k≥2. Không bỏ cam kết tương quan; lịch định trước không đủ. |
| §6.2 / §22 | M04–06 | First trong Lean đếm số xung thêm sau xung đầu. Vì vậy max(i,j)+2 chính là 1+max(t(F),t(J)). Khi không có lần vượt, dùng điều kiện đạt được của M04, không gọi M05 thiếu giả thiết. |
| §6.3 / §23 | M07–09 | Khi không đọc trực tiếp được, cần nghe, khuếch đại đúng hướng, đọc. M09 chỉ loại lịch cố định nếu δ≤2ε. Giữ mẫu ở đây chỉ xét trong chuẩn bị, khác ĐL 3. |
| §7 / phụ lục I | Lập luận trên giấy | Tách từng hành động hữu hạn và các nhánh min, lượng hóa phản hồi thực. Các hệ số, kể cả w, phải cố định hữu tỉ. Bước ghép cây chỉ là tồn tại, không cho chương trình khả thi. |

**Thử độc lập bằng số.** checks.py dùng phân số để tính lại các hàng của bảng và hình từ công thức, không đọc kết quả Lean. Đường cơ sở theo đơn vị 1/128 cho 8, 12, 20, 29, 43/2, 27/4, 0. Hai hàng theo đơn vị 1/256 là 16, 26, 46, 135/2 và 16, 22, 34, 97/2. Dùng dấu > chứ không dùng ≥. Năm nhật ký Test-*.log lưu kiểm thử cổng và các bài toán rời rạc có đối chiếu độc lập. Kiểm thử không thay thế chứng minh trên số thực.

## 4. Dẫn chứng và ranh giới đóng góp

Dùng số của R3; V đánh số riêng. Bảy tài liệu của V tương ứng theo thứ tự với R3 [21], [15], [17], [22], [23], [18], [24]. So sánh theo câu hỏi và giả thiết, không dùng số bài tìm thấy làm bằng chứng về tính mới.

- [1–5] Tiền lệ trực tiếp về bốn giá trị, song dàn, hai mức và hệ quả. Đặc biệt [4], Định nghĩa 4, chỉ so phần phép nối chung. Ký hiệu đồng thuận trong dự án không dùng làm lý do nhận một phép toán mới.
- [6–8,19] Phân biệt phụ thuộc hàm, tính liên tục, quan sát hữu hạn và kiểm chứng thống kê. Không gán cho các tác giả những định lý về α/Θ. [9], sau (4.4), dùng để nhận dạng điều kiện thứ tự, không phải nguồn của chương trình sinh nhân chứng.
- [10–12,20] Lịch sử của chính dự án: Zenodo DR0149-r3 không phải bản đóng băng đến DR-0201. Bài trên alphaXiv và mã DR-0197 được dẫn để chỉ phần đã công bố trước, không phải bình duyệt độc lập. Commit [20] là căn cứ cho kiểm chứng; bốn tệp Lean bổ sung đi riêng.
- [13], phương trình (10), [14], Định nghĩa 1 và Định lý 3, đối chiếu nguyên lý biểu diễn bằng lát cắt. Không đồng nhất điều kiện trù mật từ dưới với một giả thiết mạnh hơn có chứa 1.
- [15], Ví dụ 6.1.7, xét dãy đầu vào; [16–17] cho bối cảnh kiểm thử thích nghi. Phản ví dụ ở §13e tính đến mọi cây nhị phân trong mô hình xóa, không bác bỏ sách.
- [21], §3.1, là so sánh trực tiếp ở giới hạn tất định hữu hạn, lá đồng nhãn. Trong [21], §3.2, luật phân phối quan sát khác lượng từ phổ quát trên tập sai số. [22] xét che giấu trạng thái ban đầu; có lịch sử làm lộ bí mật khác với có chiến lược luôn phân loại được.
- [18,23] cho thấy đã có phân biệt mô hình chủ động với sai số. Không đồng nhất phân biệt lỗi của hệ với giữ mọi cặp mẫu ban đầu cùng nhãn. [24] chỉ cung cấp công cụ khử lượng từ; cách mã hóa lịch sử của bài này phải tự biện minh.

**Đánh giá.** Luận điểm hẹp nên gửi phản biện là sự kết hợp của tiêu chí hai thời điểm rõ, điều kiện giữ điểm gốc, cặp cận bảo toàn chiến lược và các ví dụ sắc trong đúng họ động lực đã nêu, kèm chứng minh hình thức. Phần tĩnh là một cách tổ chức và phân tách các mức thông tin; nhiều nguyên lý riêng lẻ đã có tiền lệ. Chưa có cơ sở khẳng định “đầu tiên”, một hệ nhận thức hoàn chỉnh, ưu thế so với tất cả logic khác hoặc khả năng hoạt động thời gian thực. Bài V có thể đọc độc lập với phép tính mệnh đề FOUR.

## 5. Trước khi gửi ra ngoài

1. Chỉ sử dụng gói đã qua package.py --check; xem README.md. Biên nhận 66 lệnh thuộc thư viện; 128 dòng báo cáo phụ thuộc thuộc bốn tệp bổ sung. Không cộng hai số này thành số định lý. LibraryTrustValidation kiểm 10.181 khai báo định lý/tiên đề và ghi 93 cạnh phụ thuộc native theo danh sách của kho. Đây không phải 93 tiên đề tự thêm hay 10.181 kết quả mới. Không suy mức tin cậy của bốn tệp bổ sung sang toàn bộ thư viện.
2. Trước khi gửi cần tác giả duyệt tên, thông tin liên hệ, khai báo AI, giấy phép và quy định công bố chồng lặp. Nếu nộp hai bản cùng lúc, khai rõ R3 §§20–28 trình bày lại mô hình ở V; không tính là hai đóng góp độc lập.
3. Chưa có bình duyệt bên ngoài. Nên nhờ người đọc độc lập thử phá chiều cần của ĐL 2, trường hợp δ=C của ĐL 3, điều kiện ρ≥wC của ĐL 4, và đọc định nghĩa giữ mẫu ở hai thiết bị. Mốc này không phát hành bản mới.
