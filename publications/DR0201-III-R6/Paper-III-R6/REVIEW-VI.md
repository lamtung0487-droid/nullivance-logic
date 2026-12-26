# Phản biện Bài III R5 và biên bản sửa R6 — 26/12/2026

**Kết luận: thu hẹp tuyên bố tính mới; chấp nhận bản sửa để chuyển cho người phản biện ngoài.** Đây là rà soát đối kháng bằng AI trong cùng dự án, không phải chứng nhận độc lập của tạp chí. Không phát hiện phản ví dụ bác bỏ phát biểu chính R5 với đúng miền và giao diện của nó. Không coi một định lý được Lean chấp nhận là bằng chứng về tính mới, hiệu quả thực thi hay sự phù hợp của mô hình vật lý.

## Điểm nghiêm trọng nhất: có thể suy lại bao nhiêu mà không cần Nullivance?

1. **Phần giao thức.** Tách báo cáo thành u và ba tọa độ còn lại. Cùng một từ trả lời đi tới chấp nhận thì ghép hai phần từ hai báo cáo vẫn giữ từ đó. Với x<z ở biên, ghép u=x với v=0,50−z cho một ca âm **khả thi**. Vì vậy mỗi lá dương chứa nhiều nhất một điểm biên chuẩn, và từ hữu hạn chỉ có đếm được. Đây là đúng phương pháp tập đánh lừa: [Goles và cộng sự, ĐN 1 và Bổ đề 1](https://arxiv.org/pdf/0912.1777); xem thêm bước quy nạp hình chữ nhật trong [Klug, ĐL 3](https://arxiv.org/pdf/2204.08037). Không trích cận logarit hữu hạn như thể nó phát biểu kết quả vô hạn. R6 tự chứng minh phép tiêm vào mọi họ phủ và dựng họ phủ khớp. Tập báo cáo khả thi không cần đóng dưới phép ghép; các ô của giao thức trên toàn không gian mới cần đóng. Đối chứng nếu cho phép hỏi chung: một bit [u+v ≥ 0,50] giải được mọi E.
2. **Cây quyết định.** Chứng cứ hữu hạn là một ô của các câu trả lời buộc cùng nhãn. [Blanc và cộng sự, §1](https://arxiv.org/pdf/2201.07736) cho đầu vào và hỏi hàm; [Kayal và cộng sự, ĐN 1–2](https://arxiv.org/pdf/2609.26757) tách một z đã cố định khỏi lớp đối diện. Bài III cho quy tắc, không cho z, cần một chiến lược cho cả miền. Đây là bài toán trên một tập con của các mã bit, có thể không compact. Trên toàn khối Boolean, phủ bởi ô trụ có phủ con hữu hạn; khi đó không có hiện tượng của R5. Không tuyên bố phá cận độ phức tạp cây quyết định.
3. **Tô pô tính toán.** [Pauly, §3](https://arxiv.org/pdf/1204.3763) phân biệt tên, tính liên tục và tính tính được. R6 chứng minh trực tiếp cho tên hữu tỉ có sai số ≤ 2⁻ⁿ ở mỗi kênh: nếu E khác rỗng, có một tên dương mà mọi tiền tố đều mở rộng được thành tên của ca âm. Không được đảo thành “mọi tên đều xấu”. Chiều âm nhận ra được bằng cận trên của tổng. Đây là ứng dụng của tính không liên tục tại biên, không phải một nguyên lý tính toán mới. Khác với nó, máy được hỏi so sánh **chính xác** ở ngưỡng hữu tỉ giải được đúng khi E chỉ chứa số hữu tỉ. Không cần E liệt kê được; chỉ cần liệt kê toàn bộ số hữu tỉ. Kết luận này và phép suy ra về máy Type-2 là lập luận trên giấy từ bổ đề Lean.
4. **Vì sao vẫn đáng giữ.** Khi đã rút ra quy tắc tổng và các báo cáo biên, phần tìm kiếm không dùng động lực α/Θ. Miền được thiết kế để tạo nhãn biên, không phải phát hiện thực nghiệm. Phần có thể bảo vệ là phép dựng trong mô hình Q cũ ở nhiễu dương, công thức cho tập ngưỡng nhỏ nhất, yêu cầu trên đường chạy thực, điều kiện đúng hai chiều cho lịch thử và bộ xuất chứng cứ. Đó là đóng góp chuyên biệt, chưa xác lập ưu tiên. ĐL 10 là phiên bản cắt khoảng của kết quả hữu hạn/tính mở; ĐL 11 đặc trưng hai nhánh với đúng dấu so sánh; ĐL 12 ghép ước lượng lưới với họ đạt được từng bán kính. Không đặt ba kết quả này ngang một lý thuyết tổng quát mới.

## Phiếu nghiên cứu

Câu hỏi: độ dài chứng cứ có kiểm soát khả năng tìm chứng cứ không? Giữ hai can thiệp trên hai bản sao của cùng trạng thái, khung vô hướng g(x)=x, nhiễu từng tọa độ trong hộp đóng bán kính 1/10 và một báo cáo lưu cố định. Máy chỉ hỏi “ngưỡng r có nhỏ hơn hoặc bằng giá trị kênh i không?”. Không nhìn thấy số thực, không lấy thêm mẫu và không được hỏi tổng hai số trực tiếp.

Đối chứng: tập biên rỗng, một điểm ở chính giữa, hai điểm phản xạ dùng chung ngưỡng, điểm ở sát đầu mút, điểm tiếp xúc đúng dấu bằng, bỏ một điểm khỏi lịch dày, lịch chỉ liệt kê các điểm dương, hết ngân sách và tiếp tục. Không giả định mệnh đề đúng trên mọi miền α/Θ. Sản phẩm cần chứng minh: điều kiện cần và đủ cho bộ hữu hạn và cho mọi bộ điều khiển tất định, quy trình xuất vị trí chứng cứ, chi phí và giới hạn của giả định số thực. Đối chiếu: SearchKernel.lean và Search.lean.

## Kết quả và cách bác bỏ các suy diễn quá mạnh

Giữ toàn bộ phần x,z ≥ 0,20 và x+z < 0,50. Trên đường x+z=0,50 chỉ giữ những điểm có x thuộc E ⊆ (0,20; 0,30). Tham số này xác định cường độ và cấu trúc như bảng trong §9. Giả thiết về nhiễu đủ mạnh để ta dựng được đúng các báo cáo gây nhầm lẫn. Chỉ dùng điều kiện tổng trên báo cáo khả thi; một báo cáo không thể xảy ra không phải chứng cứ biết.

- **Ngắn không đồng nghĩa dễ tìm.** Mỗi báo cáo riêng chỉ cần tối đa hai ngưỡng. Với E là cả khoảng mở không có máy so sánh tất định nào luôn dừng đúng. Đây là bất khả thi do giao diện, không phải thiếu thông tin khi được thấy các số.
- **Từng trường hợp dừng không có nghĩa thời gian bị chặn.** Nếu E là các số hữu tỉ trong khoảng, tồn tại lịch đếm được. Không có cận đều về độ sâu vì như vậy hợp ngưỡng trên cây đến độ sâu ấy sẽ là một bộ hữu hạn dùng chung.
- **Bộ nhỏ nhất khi E hữu hạn** là E hợp với ảnh qua x ↦ 0,50−x. Nếu E rỗng, không cần phép hỏi. Điểm 0,25 chỉ cần một giá trị ngưỡng, nhưng bắt buộc phải dùng trên hai kênh. Không kết luận số lượt hỏi tối ưu. Điều kiện bao hàm chỉ được phát biểu cho bộ hữu hạn. Hai đầu đoạn không thuộc miền tham số E; ở đầu đoạn phép dịch xuống một tọa độ có thể ra ngoài miền.
- **Một lịch dày chưa đủ.** Tại báo cáo (0,23; 0,27), cần đúng 0,23 trong lịch thử theo cặp. Ngược lại, lặp mãi 0,23 thì bỏ sót báo cáo âm (0,24; 0,25). Điều kiện dày chỉ cần cho quy tắc thử hai câu cùng đạt hoặc cùng trượt, không phải cho mọi máy.

## Vì sao chứng minh về máy không chỉ là suy đoán từ bộ ngưỡng

Ở báo cáo biên (x, 0,50−x), nếu thiếu ngưỡng x trong số các ngưỡng đã hỏi, giảm x xuống mức lớn nhất không vượt x trong tập ngưỡng vừa hỏi có thêm mốc 0,20. Tất cả câu trả lời giữ nguyên nhưng nhãn đổi. Làm tương tự với tọa độ còn lại. path_spec chứng minh bằng quy nạp trên nhiên liệu rằng trùng bit của đường chạy thực tế bắt buộc trùng kết quả. path_lower buộc hai giá trị ngưỡng xuất hiện trên chính đường đó. Tập ngưỡng từ mọi độ sâu hữu hạn chỉ đếm được. Chiều thuận xây lịch chứa E và các số hữu tỉ.

Bộ tìm kiếm lấy một luồng cặp bit, bắt đầu ở k và được đọc N cặp. first_hit mô tả chính xác chỉ số j và nhãn được xuất. pairs_exact đếm j−k+1 lần đọc cặp nếu tìm được, N nếu hết ngân sách. scan_resume chứng minh có thể tiếp tục từ k+N trên cùng luồng. Trong R5, exported dùng Cert: so trùng toàn bộ mảng bit của tối đa hai giá trị ngưỡng trên bốn kênh. Điều này tự nó chưa phát biểu chỉ cần hai bit. R6 dùng two_bit_export chứng minh chỉ cần khớp đúng cặp bit đã đọc khi biết mốc q; two_bit_local và one_port_fails cho cận khớp tại biên. Không coi địa chỉ kênh hay số thực q là miễn phí truyền tin. Không tính chi phí sinh lịch và thực hiện so sánh số thực, không xác thực nguồn dữ liệu.

**Giới hạn tính toán.** Đếm được không kéo theo có thuật toán liệt kê hiệu quả. palette_barrier chứng minh với bất kỳ bảng ngưỡng đếm được ấn định trước, kể cả bảng dày, vẫn có một miền chỉ một điểm biên mà bảng ấy không thể giải, dù có bộ hữu hạn khác giải được. Không có mâu thuẫn: ở định lý tồn tại, bảng ngưỡng được chọn sau khi biết miền. Chỉ lõi quét trên luồng bit là chương trình không cần phép chọn cổ điển; phần nối với số thực là đặc tả toán học.

## Đối chiếu và phạm vi đóng góp

- [Genin và Kelly, ĐL 1.1](https://arxiv.org/pdf/1707.09378) và [Achilleos và Kyriakou, ĐL 5.3](https://arxiv.org/pdf/2606.23975): kiểm chứng hữu hạn và tính mở có tiền lệ. Ở đây cần hai nhãn và cùng một họ so sánh.
- [Hancock, Pattinson và Ghani, ĐL 2.1](https://arxiv.org/pdf/0905.4813): biểu diễn hàm trên luồng đầy đủ bằng cây. Trong bài III chỉ yêu cầu dừng trên báo cáo khả thi, không phải toàn bộ không gian luồng.
- [Karlova, tr. 72](https://doi.org/10.4995/agt.2015.3161): phản đường chéo rời rạc trong mặt phẳng Sorgenfrey là cấu hình cổ điển. Điều kiện đếm được trong bài này liên quan đến tìm chứng cứ bằng ngưỡng, không phải định lý mở rộng hàm liên tục.

Phần riêng được đề xuất là mô hình sai số dương với mục tiêu Q gốc, các ngưỡng bắt buộc trên đường chạy và phân loại khớp hai chiều, cùng quy trình xuất chứng cứ đã đối chiếu bằng Lean. Không nhận tính mới cho nguyên lý tô pô, thao tác duyệt hay tính đếm được nói chung. Tra cứu không chứng minh quyền ưu tiên.

## Tái lập và ranh giới kiểm chứng

Mã và lệnh trong README.md, bản đồ định lý trong CLAIM.md. Cổng thư viện và các phụ lục tách rời. Xem evidence/receipt.json để biết kết quả từng lệnh, gồm lake build, ResearchValidation và RecognitionValidation. Không diễn giải hai audit có phụ thuộc native của thư viện như tiên đề mới của bài.

- Bảy phụ lục: 84+35+48+15+4+25+14 = 225 mục kiểm toán. Sáu tệp Lean R5 giữ nguyên từng byte. R6 thêm Audit.lean. Cổng nền 66/66 lệnh, 230 mô-đun và 64 tệp kiểm toán. Chỉ propext, Quot.sound và Classical.choice được phép; bốn định lý của lõi quét chỉ báo propext, Quot.sound.
- Tám #guard trong SearchKernel.lean dùng số nguyên phần nghìn để kiểm ví dụ ở §9. Mã quét chỉ sử dụng các bit. Ba báo cáo (0,23; 0,28), (0,23; 0,27), (0,23; 0,26) lần đầu có chứng cứ tại lượt 1, 3, 2 với lịch 0,220; 0,235; 0,230. Chỉ số Lean bắt đầu từ 0.
- spectrum.py thử 1.024 tổ hợp miền và bộ ngưỡng trên lưới nhỏ, 8.640 cách chia cửa sổ và ba đối chứng tại biên. Không lấy kết quả hữu hạn làm chứng minh cho tập không đếm được. Các ví dụ về ba loại tập dùng tính đếm được của số hữu tỉ và tính không đếm được của khoảng thực; cấu trúc chung được chứng minh trong Lean.
- Chưa có phép chứng thực phần cứng, thời gian thực, thuật toán sinh mọi hằng số thực hay đánh giá của phản biện ngoài. Nên nhờ một chuyên gia ngoài dự án đánh giá tính mới của các đặc trưng riêng. Bản này chưa gửi đi.
