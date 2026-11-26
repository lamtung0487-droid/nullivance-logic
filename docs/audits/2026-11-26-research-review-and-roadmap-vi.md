# Rà soát nghiên cứu Nullivance và kế hoạch sau DR-0196

Ngày 26-11-2026. Đường cơ sở: nhánh chính ở ổ F, `7eb0fc9`. Đây là rà soát
nguồn nghiên cứu, không phải một DR toán học mới, đính chính bản lưu trữ từ xa
hay một lần bình duyệt độc lập. DR-0197 chưa được coi là đã chứng minh.

## Kết luận và độ phủ

Luận điểm nên tổ chức lại toàn chương trình: **quan sát nào đủ để chứng nhận
một mệnh đề, khi nào không thể, và thuật toán hữu hạn nào có thể trả bằng
chứng cho chính mệnh đề đó?** Lõi logic ấn định nghĩa của công thức. Lý thuyết
nhận biết ấn định điều quan sát cho phép kết luận. Bộ đọc, bộ lưu và mô hình
chi phí là các triển khai tham chiếu phục vụ hai tầng trên.

Một lượt rà có ba mức bằng chứng khác nhau: (i) kiểm kê và biên dịch thư viện
đang dùng, chạy các tệp audit; (ii) đọc đối chiếu có chủ đích các phát biểu
dưới đây, đặc biệt ở ranh giới giữa hai tầng; (iii) các nghĩa vụ còn mở.
Không phải đọc và tái chứng minh độc lập từng bổ đề hay thẩm định thực nghiệm.
Có 196 bản ghi DR đánh số 0001–0196, ngoài mẫu 0000; các tệp JSON biên nhận
không phải định lý. Sổ cái chương 1–5 có 262 mục, gồm cả định nghĩa/quy ước:
248 VERIFIED, 2 PROVEN, 12 REFUTED. Không dùng các số đó làm tỉ lệ hoàn thành.
Hai mục PROVEN là quy ước cú pháp 1.4 và độ phức tạp 4.32, không phải hai
lỗ hổng tương đương trong chứng minh. Sổ cái không thống kê mọi kết quả nhận biết.

| Phần | Kết quả có thể bảo vệ | Phép thử phân biệt / giới hạn |
|---|---|---|
| Cú pháp, FOUR, ngữ nghĩa liên tục (ch. 1–2) | Hai kênh bằng chứng độc lập; phép chiếu theo ngưỡng giao hoán với đánh giá công thức mệnh đề (`Continuous.exact_projection`). | Không đồng nhất hai kênh với hai xác suất bù nhau. FOUR và phép đồng thuận có tiền lệ; không lấy bảng bốn giá trị làm tuyên bố tính mới. |
| Tableau, hệ quả, tìm kiếm (ch. 3–4) | Đúng đắn/đầy đủ mệnh đề; phân biệt quan hệ suy dẫn với máy tìm kiếm và lịch chọn nhánh có tiến triển. | `tableauCloses_iff_closes` nối hai mệnh đề quy nạp, không sinh tệp cây chứng minh. Lịch cho phép đứng yên vô hạn không thuộc định lý tiến triển. 4.32 có phép giảm và cận kích thước trong Lean, chưa có toàn bộ bao gói lớp coNP trong Lean. |
| Lượng từ hữu hạn và replay (DR-0007–0020) | Hệ đã sửa `QClosesExtCore.complete_of_unsat`; phải giữ đúng loại nhánh, phép chiếu và loại chứng nhận (core/membership). | DR-0019 bác bỏ chiều ground → replay head-sensitive tổng quát; DR-0187 còn cho replay đóng nhưng ground khả thỏa ngay trên vết admissible. Đây không phải phản ví dụ cho đầy đủ của hệ đã sửa. |
| Lượng từ vô hạn (DR-0021 trở đi) | Có ngữ nghĩa và các lớp đủ điều kiện để phép chiếu đúng. | Supremum bằng ngưỡng mà không đạt ở phần tử nào phá chiều chiếu của tồn tại; xem `InfiniteFO.formula_projection_counterexample`. Không khẳng định đầy đủ vô hạn không điều kiện. |
| alpha/Theta và nhận biết (ch. 5; DR-0027–0149) | `recognizable_iff_fiber_constant`: trạng thái có cùng quan sát phải thống nhất về thuộc tính; `Recognizable` không tự cho thuật toán. Có bộ dò trên các giao thức cụ thể, chứng cứ hữu hạn, kết quả dừng có điều kiện. | DR-0027 có phản ví dụ cho việc chỉ quan sát ảnh khởi tạo. DR-0148/0149 phân biệt “tuần hoàn” với “đã biết cận chu kỳ”: một đoạn im lặng không tự chứng minh vĩnh viễn không có tiếp xúc. Không đồng nhất mô hình với nhận thức người hoặc cảm biến thật. |
| Triển khai luồng, import, chi phí (DR-0150–0186) | Những định lý bảo toàn kết quả qua biến đổi chương trình và hạch toán trên thao tác đã định nghĩa có giá trị triển khai. | Ví dụ DR-0186 chỉ đếm nút danh sách còn sống ở pha xuất dưới chính sách giữ tham chiếu chỉ định; không phải phép đo heap, GC, mili giây hay năng lực AI. Không tính mỗi bản tinh chỉnh bộ đếm như một phát hiện logic độc lập. |
| Dữ liệu tương quan, hộp, công thức (DR-0187–0193) | Phải có trạng thái khả thi trước khi chứng nhận phổ quát. DR-0190: ở **một ngưỡng, danh sách nguyên tử hữu hạn**, hiện thực hóa hai **mẫu bit** là tiêu chí chính xác cho lớp công thức đã nêu; có chứng nhân hoặc công thức phân biệt cho đầu vào hữu hạn. | Không cần cả hai góc số thực nằm trong tập. Ví dụ cân bằng của DR-0189 dùng ảnh khởi tạo và quan sát tổng, không chứng minh điều gì về mọi động lực alpha/Theta. DR-0193: các hàng là những khả năng thay thế. |
| Đo lặp, cập nhật, lưu/khôi phục (DR-0194–0196) | Các hàng **cùng trạng thái**, cùng lược đồ, khoảng đóng là cận cứng và không có ràng buộc liên tọa độ nào khác: giao chính xác hoặc hai nguồn mâu thuẫn; kết quả sau thêm dòng và khôi phục được đối chiếu với chạy lại. | Đây là giao chứ không phải hợp như DR-0193. Chứng cứ mâu thuẫn đầu tiên không phải tất cả mâu thuẫn. `save_inj` đơn ánh trên **state**, không đơn ánh trên **history**; `restore_iff` giả định lịch sử gốc cung cấp riêng. |

## Sai lệch và xử lý

1. **Sửa cách phát biểu 3.6 và ma trận 3.5.** Hai quy nạp Prop dịch qua lại theo
   constructor; chứng minh hợp lệ, nhưng không đủ cho khẳng định về cây dữ liệu
   có thể xuất. Bổ sung phản ví dụ DR-0187 ngay sau cầu nối 3.77 để ngăn đảo
   sai chiều. Không đổi định lý, tiên đề hoặc trạng thái toán học trong sổ cái.
   Cụ thể, trong danh sách mô-đun của [bản thảo lõi](../../papers/npl-core/main.tex),
   cụm “explicit proof trees” cần đọc là “an inductive closing-derivation
   predicate equivalent to Closes”. Đó là đính chính cho người đọc; không
   thay đổi byte của bộ DR0149-r3.
2. **Tách báo cáo tiên đề chọn mẫu khỏi kiểm kê thư viện.** Cổng trước kiểm
   chính xác danh sách *đã in*, không suy ra danh sách của mọi định lý. Audit
   mới duyệt môi trường sau khi import gốc theo module sở hữu, kể cả tên được
   sinh tự động; phân biệt tiên đề nền, phụ thuộc quyết định native và tên lạ.
   Đây là kiểm tra môi trường Lean đã biên dịch, không phải chứng nhận compiler
   hay giả thiết ngoài đời. Biên nhận và số liệu thực chạy ghi bên dưới.
3. **Thu hẹp định hướng công bố.** Giữ riêng bản công bố DR0149-r3, nguồn nghiên
   cứu sau đó và mã thực nghiệm chưa được chứng minh. Tài liệu
   `references/npl-positioning.md` đã nhận quan hệ với Belnap–Dunn/FDE;
   DR-0189 đã đối chiếu bước đầu với Genin–Kelly/Vickers. Không có đánh giá
   tính mới toàn văn độc lập trong lượt này.
4. **Sửa chỉ dẫn chạy sai cổng.** Script phát hành 0.7.1 đòi CITATION.cff
   ghi 0.7.1, trong khi checkout hiện hành ghi DR0149-r3. Chạy chẩn đoán
   tái hiện đúng lỗi phiên bản trước bước Lean. Sửa WORKFLOW để phân tuyến
   0.7.1, DR0149-r3 và mã nghiên cứu hiện hành; không hạ điều kiện của script
   cũ, cũng không đổi nhãn bản đã công bố cho qua cổng.

### Phát hiện về tiên đề trong bản đã biên dịch

Không suy số tiên đề bằng cách đếm chuỗi trong source. Audit dùng tên
module sở hữu và `Lean.collectAxioms` cho từng theorem/axiom hiện diện sau
khi import thư viện gốc: **9.606 khai báo**, **46 tiên đề sinh bởi
native_decide**, **47 khai báo định lý phụ thuộc ít nhất một trong số đó**.
Danh sách có 93 cặp vì còn ghi 46 cạnh tự tham chiếu của chính các tiên đề.
Không phát hiện tên tiên đề ngoài ba tiên đề chuẩn và 46 tên sinh nêu trên
ở phạm vi đã kiểm. Đây không phải 46 tiên đề toán học mới của Nullivance.
Một ví dụ không hiển nhiên là `equalityTransitivityBoundary_theory_repaired`
kế thừa phụ thuộc của một khai báo khác. Danh sách chính xác để đối chiếu:
[`LibraryNativeDependencies.txt`](../../scripts/LibraryNativeDependencies.txt).
Không dùng danh sách này để nới hai ngoại lệ của các audit thông thường.

Đối chiếu các tên vừa tìm với khối phát biểu chương 2 đã phát hiện chú thích
“Axiom audit” không ghi rõ phạm vi ở **2.101, 2.104, 2.110, 2.111, 2.113,
2.114, 2.115 và 2.116**. Đã sửa cả tám: ghi tên ví dụ cần tin phép tính native,
không đánh đồng chúng với chứng minh cấu trúc. 2.97 đã được sửa trước đó;
không nhận lại công việc ấy. Không có căn cứ từ phát hiện này để bác bỏ
ngữ nghĩa FOUR hay tính đầy đủ của tableau.

## Kế hoạch theo thứ tự phụ thuộc, không theo số mô-đun

| Ưu tiên | Câu hỏi, đầu ra | Tiêu chí kết thúc / điều kiện dừng |
|---|---|---|
| P0 – kỷ luật kiểm chứng | Mỗi phát biểu trọng tâm có định lượng, giả thiết, tên Lean, nguồn phản ví dụ, mức tin cậy và lệnh tái lập. Gắn bản đính chính vào bản thảo làm việc trước lần xuất bản khác. | Không gắn nhãn kernel-only cho mục còn dùng native; không sửa bản phát hành lịch sử; mọi thay đổi trong danh sách phụ thuộc phải được xem lại. |
| P1 – đóng DR-0197 có giới hạn | Dùng **lại** tiêu chuẩn thớ quan sát DR-0027 và cặp lịch sử trùng snapshot ở DR-0196 để chứng minh không có bộ giải mã lịch sử chung. So sánh với bản tham chiếu độc lập, trả hàng/byte sai đầu tiên hoặc thiếu/thừa; chứng minh chấp nhận khi và chỉ khi hai lịch sử bằng nhau và tính chi phí theo tiền tố chung. | Test rỗng, hàng rỗng, trùng, đảo thứ tự, đổi dòng dư mà không đổi cực trị, byte cuối, thiếu/thừa. DR-0072/0073 đã bác bỏ tính đơn ánh của digest hữu hạn ở mô hình của chúng: không lặp lại, không đồng nhất xác thực nguồn với bằng nhau của byte. Xong mốc này thì dừng mở rộng codec nếu chưa có câu hỏi toán mới. |
| P2 – trọng tâm toán nhận biết | Chọn **một** họ trạng thái liên kết và một phép quan sát có thể tính được. Ví dụ thử một ràng buộc tuyến tính hữu tỉ liên kênh ở ngưỡng cố định. Tận dụng DR-0190 thay vì đoán lại tiêu chí hai góc: quyết định được hay không việc hiện thực hóa hai mẫu bit trên tập khả thi mà không liệt kê bảng? | Phát biểu cầu nối từ miền cụ thể tới định giá; xử lý riêng miền rỗng và biên bằng ngưỡng; có nhân chứng hoặc phản ví dụ/công thức phân biệt; so với liệt kê ở miền nhỏ. Nếu chỉ dùng ảnh khởi tạo thì đặt đúng tên là kết quả tĩnh. Không thêm tiên đề để ép chiều cần. |
| P3 – hữu hạn/vô hạn | Chỉ sau P2, chọn một toán tử lượng từ và một lớp mô hình cụ thể. Xác định chiều nào cần tính đạt ngưỡng/đều đặn, dùng lại DR-0021 và các mảnh đã có. So sánh nhận biết bằng hữu hạn quan sát với thuộc tính của toàn bộ luồng. | Một định lý có giả thiết đủ rõ, một phản ví dụ khi bỏ giả thiết, hoặc một kết quả bất khả phân biệt. Không hứa đầy đủ vô hạn hay thời điểm dừng đều. |
| P4 – nghĩa vụ lõi độc lập | Theo nhu cầu: cây chứng minh như dữ liệu và bộ kiểm tra riêng; hoặc cầu nối từ phép giảm của 4.32 tới API độ phức tạp chuẩn. Không trộn hai bài hoặc nâng nhãn bằng thử nghiệm. | Cây: kiểm chứng soundness của checker và khả năng sinh ở phạm vi đã chọn. Độ phức tạp: mã hóa đầu vào, thời gian đa thức, quan hệ với lớp coNP; nếu chưa đủ thì duy trì PROVEN. |
| P5 – tổng hợp & phản biện | Viết bản thảo xoay quanh câu hỏi nhận biết, gom các tối ưu hạ tầng vào phụ lục. Lập bảng “đã có trong văn liệu / chứng minh trong dự án / còn chưa rõ” với tài liệu gốc. | Đối chiếu từng headline với giả thiết Lean và một trường hợp nó không áp dụng; tách chứng minh, ví dụ tính được và hiệu năng đo thực. Chỉ công bố khi có quyết định riêng. |

**Quy tắc đầu tư:** mỗi mốc mới phải làm thay đổi ít nhất một câu trả lời
(nhận biết được gì, cần giả thiết nào, có nhân chứng nào, chi phí nào vừa được
chứng minh cho một thuật toán xác định). Kết quả âm và phản ví dụ là đầu ra
đạt yêu cầu. Không dùng tổng số commit hay thời gian chạy để đánh giá giá trị toán.

### Một ví dụ để định hướng P1 và P2

Nếu một kênh có hai hàng `[0,10]`, `[2,8]`, thêm hàng `[1,9]` hoặc `[0,9]`
đều giữ nguyên giao `[2,8]`. Trong hai lịch sử cùng độ dài này, cả hai
đầu mút chặt nhất vẫn do hàng thứ hai cung cấp. Vì thế, kể cả lưu số hàng
và hàng làm chứng cho từng đầu mút cũng chưa đủ để nhận ra hàng thứ ba
ban đầu là hàng nào. Đây là ví dụ về **thông tin bị mất**, không phải lỗi
trong bộ tính giao. P1 chỉ có thể kiểm tra lịch sử nếu nói rõ nó so với
nguồn độc lập nào. Không có nguồn đó thì câu trả lời đúng là bất khả phân biệt.

P2 hỏi một câu khác: giả sử hai kênh `x,y` cùng nằm trong `[0,1]` nhưng còn
phải thỏa `x+y=1`. Ở ngưỡng `1/2`, hai kênh có thể cùng đạt ngưỡng tại
`(1/2,1/2)`, nhưng không thể cùng dưới ngưỡng. Nếu quên phương trình và
chỉ giữ hai khoảng thì `(0,0)` lại có vẻ khả thi. Bởi vậy phải phân biệt
*tính được hộp bao* với *quyết định một mẫu bit có thực sự khả thi*. Ví dụ
này minh họa câu hỏi chứ không phải một định lý mới về động lực alpha/Theta.

## Tái lập và bằng chứng của lượt rà soát

Từ thư mục gốc dự án, với toolchain đã ghim:

```powershell
python -B scripts/Test-LeanResearchGate.py
python -B scripts/Verify-LeanResearch.py --jobs 5
./scripts/Verify-ManuscriptLeanRefs.ps1
python -B scripts/Test-ResearchPublicationEvidence.py
python -B scripts/Test-ObservationFile.py
python -B scripts/Test-IntervalFile.py
python -B scripts/Test-JointMeasurements.py
python -B scripts/Test-JointAppend.py
python -B scripts/Test-JointSnapshot.py
```

Ngày 26-11, Lean 4.32.1: **217/217** mô-đun có đường import từ gốc,
**58/58** tệp kiểm tra qua, **60/60** lệnh thành công (gồm phiên bản Lean
và `lake build`). Cả `ResearchValidation`, `RecognitionValidation` và
`LibraryTrustValidation` nằm trong số này. **282** đầu vào giữ nguyên từ đầu
đến cuối lượt. Biên nhận: `output/lean-research/20261126T161705Z-187f53ca/receipt.json`;
SHA-256 `e7368b7ebdb89eafb953a4ad664a0d10d5bed49b68215c7581ea4735708e4219`.

11 kiểm thử của chính cổng và 20 kiểm thử mã đóng gói/kiểm chứng công bố đã
qua. Kiểm tra hai bản thảo phân giải được **149** tên khai báo Lean. Đây là
kiểm tra tham chiếu, không xác nhận mọi câu văn tương đương định lý được dẫn;
không có bản PDF mới, thử nghiệm robot hay đánh giá tính mới trong lượt này.

Cả năm kiểm thử trên tệp thật ở cuối danh sách đều thành công. Ở fixture khôi
phục, 3 hàng cho snapshot dài 25 byte, chi phí khôi phục 98 đơn vị của mô hình;
cả 3 kết quả sau khôi phục khớp với chạy liên tục, kể cả chỉ số nguồn. Đổi
hàng dư mà giữ nguyên tóm tắt vẫn được chấp nhận, đúng với đặc tả DR-0196.
[Bản kê bằng chứng](2026-11-26-research-review-evidence.json) ghi mã băm của
biên nhận, các script bổ trợ và log thực chạy. Log bổ trợ nằm cạnh biên nhận.
