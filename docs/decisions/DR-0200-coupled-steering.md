# DR-0200 — Điều khiển phép đo ghép α và Θ: giữ nhãn hay giữ cả mẫu?

**Kết luận.** Có thể bảo đảm nhận biết Q ban đầu bằng cách khuếch đại có
chọn lọc, dù không có chiến lược nào vừa nhận biết Q vừa giữ được sự phân
biệt giữa mọi trạng thái ban đầu cho đến lúc đọc cuối. Đây là hai đòi hỏi
khác nhau. Kết quả chính là phân loại chính xác ba miền nhiễu của một họ
thiết bị, không phải khẳng định mọi can thiệp đều có lợi.

Mốc sau [DR-0199](DR-0199-cross-activation.md). Dùng `Device`, `Policy`,
`Correct`, `Safe`, `Win` và `Follows` của [DR-0198](DR-0198-destructive-recognition.md).
Không thay Q, α, Θ, phép nối, quy tắc hệ quả hoặc tiên đề. Tiền tố Lean:
`Nullivance.Recognition.Destructive`.

## Phiếu nghĩa vụ

- Mục tiêu: xác định Q của trạng thái x trước can thiệp, với ít nhất một
  bản gốc khả thi. Người đo biết luật, miền, ngân sách và các phản hồi;
  không được xem x, sai số hay trạng thái ẩn s.
- Kiểm tra cả điều kiện đủ và cận dưới cho **mọi** cây thích nghi được phép.
  Một hành động tiêu một lượt kể cả khi bỏ qua phản hồi. Có thể dừng sớm.
- Bẫy: chọn hành động theo chính phản hồi chưa nhận; đổi Q(x) thành Q(s);
  nhầm tách từng cặp với tách đồng thời; quên trường hợp chạm biên;
  nhầm giữ nhãn với khôi phục mẫu. Lịch sử bất khả thi không phải bằng chứng.
- Kết quả cần đối chiếu: `Steering.guide_iff`, `Coupled.exact_budget`,
  `possible`, `no_fixed`, `strong_iff`, `check_spec`. Kiểm thử đối nghịch ở §5.

## 1. Khi nào một can thiệp đánh mất thông tin cần biết?

Xem [RecognitionSteering.lean](../../Nullivance/Nullivance/RecognitionSteering.lean).
Cho không gian trạng thái S và hành động A bất kỳ (kiểu Lean Type), tín hiệu
thực v(s,a), chuyển trạng thái xác định T(s,a), phản hồi y thỏa
|y−v(s,a)| ≤ ε với ε ≥ 0. Đọc trước, chuyển sau. Sai số có thể bất lợi ở
mỗi bước nhưng không làm thay đổi T. Lịch sử xác định tập B các cặp
(x,s) gốc–hiện tại; B[a,y] giữ đúng các cặp phù hợp y rồi chuyển s sang T(s,a).

**Không nhập nhầm nhãn** (`Intact`). Ở cùng lịch sử, nếu hai mẫu gốc còn
khả thi tại cùng trạng thái hiện tại thì chúng phải cùng nhãn P. Đây là bảo
toàn thông tin tương đối với lịch sử, không yêu cầu P(s) = P(x).

**Tiêu chuẩn một bước** (`overlap`, `preserves_iff`). Hành động a giữ
Intact sau mọi y khi và chỉ khi với mọi cặp trong B có nhãn gốc trái nhau:

    T(s,a) = T(t,a)  ⇒  |v(s,a) − v(t,a)| > 2ε.

Nếu độ lệch không quá 2ε thì trung điểm là phản hồi chung; chiều ngược
theo bất đẳng thức tam giác. Khi hai trạng thái nhập làm một, không có thí
nghiệm tương lai nào bảo đảm tách lại hai nhãn trên nhánh chung, bởi
`incompatible`. Ngược lại, nếu chính phản hồi tách chúng thì nhập trạng
thái không làm mất nhãn. Không đòi tính đơn ánh vật lý của T.

**Miền sẵn sàng** (`Ready`). Hoặc các nhãn đã đồng nhất, hoặc có **một**
hành động chung tách mọi cặp trái nhãn với độ lệch > 2ε. Theo `gap_iff`,
điều sau tương đương với mọi tập sau phản hồi của hành động ấy có nhãn
đồng nhất. Chọn bit đúng khi còn ít nhất một mẫu nhãn đúng. Nhánh rỗng
có thể gán tùy ý trong cây nhưng không dùng làm kết luận quan sát.

**Điều khiển hữu hạn** (`guide_iff`). Với k bước dẫn, cần đạt Ready ngay
hoặc chọn một hành động sao cho sau mọi phản hồi vẫn Intact và đạt đích
với k−1 bước còn lại. Tại k=0 phải Ready. Điều kiện này tương đương
`Win(B,k+1)`: chiều thuận nối cây dẫn với tối đa một lần đọc; chiều ngược
dùng quy nạp trên ngân sách và `intact_of_win` tại từng cây con. Đây là
đặc trưng ngữ nghĩa, **không** phải thuật toán tổng quát trên miền thực.
Intact riêng lẻ không đủ: có thể giữ các trạng thái khác nhau nhưng không
còn cách đo nào tách chúng vượt nhiễu.

## 2. Thiết bị ghép hai chiều

Xem [RecognitionCoupled.lean](../../Nullivance/Nullivance/RecognitionCoupled.lean).
Dùng GenState của khung vô hướng DR-0028. Đặt c = 1/4, a = α⁻, θ = Θ⁻
tại tọa độ duy nhất, u = c−θ. **c là mốc của thiết bị, không phải điểm
trung tính của Q**, vẫn là 1/2. Với 0 < δ ≤ c, mẫu gốc có x = 0 hoặc
δ ≤ x ≤ c và một trong hai hướng:

| Hướng b | Phía thuận (α⁺,θ⁺) | Phía nghịch (a,θ) |
|---|---|---|
| + | (0,0) | (x,c−x) |
| − | (0,1) | (x,c+x) |

Ở đây x viết cho biên độ, không phải toàn bộ mẫu như §1. Theo `original`
và `Alpha.scalarQ`, Q ban đầu đúng đúng khi x = 0: khi ấy cả hai phía có
cường độ bằng 0 và cấu trúc khác 1/2. Với x > 0, a > 0 đã bác bỏ Q.
Có cả hai nhãn ở cả hai hướng. Đặt Z = (0,1/2).

| Hành động | Đọc trước sai số | Sau khi đọc |
|---|---|---|
| listen | θ⁺ | thuận := Z; giữ nguyên nghịch |
| pulse + | θ⁺ | thuận := Z; nghịch := (w,c−w), w = min(c, abs(a+u)) |
| pulse − | θ⁺ | thuận := Z; nghịch := (w,c−w), w = min(c, abs(a−u)) |
| takeSample true | a | cả hai := Z |
| takeSample false | θ | cả hai := Z |

Mỗi xung cập nhật **cả α và Θ bằng cả hai tọa độ**. Không tra biến b trong
luật chuyển. Có tương tác hai chiều, nhưng hai đầu ra phụ thuộc cùng w:
đây là phép ghép suy biến, không phải động lực hai chiều tổng quát.
Thiết bị không nhận dữ liệu như thời gian, số lượt đã dùng hoặc nhãn Q.
Điều khiển phản hồi diễn ra chủ yếu tại lần listen đầu; không có nhiễu động
trong trạng thái. Cơ chế xung là giả thiết mới, không suy từ logic FOUR.

Trên miền trên, `mix_eq` cho bảng sau bằng thế u = ±x:

| Hướng thật | pulse + | pulse − |
|---|---|---|
| + | D(x) | 0 |
| − | 0 | D(x) |

D(x) = min(c,2x); số trong ô là biên độ mới, hướng sau xung luôn là +.
Nếu chọn sai, mẫu x = δ và mẫu x = 0 cùng hướng cho cùng tín hiệu trước
khi nhập làm một. Biết hướng **sau** xung thì quá muộn (`pulse_loss`).
Ngược lại `listen_intact` đúng cho mọi mức nhiễu vì a vẫn nguyên vẹn.

## 3. Phân loại chính xác

Đặt η = 2ε. Với ngân sách k, `exact_budget`, `growth` và `threshold` cho:

    Win(k) ↔ (k ≥ 1 và η < δ)
             hoặc (k ≥ 2 và η < c và η < 2^(k−2) δ).

`steer` là dạng tương đương cho k bước dẫn và một lượt đọc. Do
2ⁿ không bị chặn, `possible` cho tồn tại ngân sách hữu hạn đúng khi η < c.

| Miền | Ngân sách nhỏ nhất | Lịch thích nghi |
|---|---|---|
| η < δ | 1 | đọc ngay α⁻ |
| δ ≤ η < c | 2 + min{n ≥ 0 : 2ⁿδ > η} | phải chọn xung theo phản hồi |
| c ≤ η | không có ngân sách hữu hạn | cả thích nghi cũng không đủ |

**Chiều đủ.** Trường hợp trực tiếp theo `immediate`. Nếu n xung đủ thì
ε < 1/8. Hỏi listen và chọn + khi y < 1/2, chọn − nếu ngược lại. Nhiễu
không thể đổi nhánh. Nếu n ≥ 1 dùng xung đã chọn rồi n−1 xung +. Dọc
đường x = 0 vẫn bằng 0, x > 0 vẫn dương. Theo quy nạp, Dⁿ(x) =
min(c,2ⁿx). Đọc α⁻ và kết luận Q ban đầu khi z ≤ ε. Cả hai nhánh đúng
cho mọi phản hồi hợp lệ (`chain_ok`, `strategy_ok`). Không suy Q hiện tại:
sau listen, phía thuận đã trung tính.

**Chiều cần.** Dùng các cặp x = 0,δ cho mỗi hướng (`hard`). Trên một
cặp, phản hồi listen chính xác luôn chung. Xung sai phá phân biệt, xung
đúng đưa về cặp cùng hướng + có biên độ 0,D(x) (`force_switch`). Dừng
sớm không thể trả hai nhãn. Nếu đọc α hoặc Θ ở khoảng cách ≤ η thì trung
điểm hợp lệ cho cả hai rồi mẫu bị xóa (`need_gap`). Theo quy nạp trên
cây (`lower`), có đường buộc phải dùng n xung và một lượt đọc với
Dⁿ(δ) > η. Nếu η ≥ δ không thể đọc ngay. Cũng không thể mở đầu bằng xung
vì nó phải đúng cho cả hai hướng: bắt buộc listen trước. Suy ra k ≥ n+2.
`schedule` và `no_fixed` còn loại mọi lịch định sẵn khi η ≥ δ: bỏ qua
các listen thì xung đầu phải vừa là + vừa là −, kể cả cho phép dừng sớm.

## 4. Giữ nhãn không đồng nghĩa với giữ bản gốc

Xem [RecognitionCoupledRetention.lean](../../Nullivance/Nullivance/RecognitionCoupledRetention.lean).
`Retains` yêu cầu hai mẫu gốc khác nhau còn có thể tạo cùng lịch sử vẫn
có trạng thái hiện tại khác nhau sau **mỗi** bước không phải đọc cuối.
Không yêu cầu sau bước đọc phá hủy. Đây là tính đơn ánh khi đã biết lịch sử,
không phải người quan sát có thể suy ra x từ lịch sử riêng lẻ.

**Định lý** (`strong_iff`). Có cây vừa đúng về Q vừa giữ sự phân biệt này
khi và chỉ khi k ≥ 1 và η < δ. Đọc ngay đủ vì chưa có bước dẫn. Chiều cần:
khi δ ≤ η, nếu vẫn thắng thì η < c. Trong nhánh +, chọn hai biên độ khác nhau
max(1/8,δ) và c. Cả hai hợp lệ, dương và không nhỏ hơn c/2. Mọi listen cho
phép cùng phản hồi. Xung đầu, dù đúng hay sai, nhập hai mẫu do bão hòa hoặc
triệt tiêu (`aliases`). Không thể né bằng cách dừng hay đọc sớm trên lịch
sử đó: cặp 0,δ cũng phù hợp cùng lịch sử (`no_retention`). Như vậy có
thể giữ câu trả lời cần thiết mà không thể giữ nguyên mọi khác biệt khác.

**Ví dụ.** δ = 1/64, ε = 1/16. Ba xung mới cho 1/8, bằng η; bốn xung cho
1/4. Lịch tối ưu: listen, một xung theo hướng, ba xung +, đọc α⁻.
Năm lượt không đủ; sáu lượt đủ nhưng không giữ được toàn bộ mẫu. Nếu
thay ε bằng 1/8 thì không có ngân sách hữu hạn nào đủ. Với δ = 1/16
và ε = 1/64, một lượt đã đủ cho cả hai yêu cầu.

## 5. Thử bác bỏ và tái lập

`Coupled.check k δ ε` trả cặp bit (có thể thắng về Q, có thể thắng và
giữ phân biệt đến trước đọc cuối). `check_spec` nối với chính trò chơi
thực nếu đầu vào hữu tỉ khớp một Config hợp lệ, gồm 0 < δ ≤ 1/4, ε ≥ 0.
Không tự kiểm tra tham số, xác thực phép đo hoặc thực thi thiết bị.
Biểu thức lũy thừa có thể tạo số lớn; không tuyên bố thời gian hằng.
Trong [audit](../../Nullivance/CoupledRecognitionValidation.lean), 10 ví dụ
bằng norm_num, 3 lệnh #eval trả (false,false), (true,false), (true,true).

[Đối chứng Python](../../scripts/Test-CoupledRecognition.py) không dựa vào
lịch tối ưu khi tìm cây. Trên lưới 1/32, giữ cả định danh gốc lẫn trạng thái
hiện tại, xét đủ 5 hành động, mọi đầu mút khoảng đóng và một điểm mỗi ô mở.
Trong một ô, cùng tập mẫu có thể phát phản hồi, và chuyển không phụ thuộc y.
Sau đọc cuối, không áp điều kiện giữ mẫu. Kiểm tra δ từ 1 đến 8 đơn vị, ε
thuộc 0–6, 8, 16 đơn vị, k từ 0 đến 8. Cả 1.296 quyết định trên 648 bộ đều
khớp; có 64 trường hợp tách hai tiêu chuẩn. Đây không phải chứng minh miền
liên tục. SHA-256 script: `c9e2fea398e92a8985c883535cf4ac46131a05fbdd2dd9d18addc3fbd3a9bc5a`.

Nguồn F: Git `5d5b735b8ad399bb55355f356af332278e081cbf` **cộng** phần
cục bộ DR-0198–0200. Dùng gói `output/DR-0200/DR-0200-reproduction.zip`
trong thư mục mới hoặc cây khớp receipt; từ thư mục gốc chạy:

```powershell
python -B scripts/Test-LeanResearchGate.py
python -B scripts/Test-CoupledRecognition.py
python -B scripts/Verify-LeanResearch.py --jobs 5
```

Lệnh cuối bao gồm các lệnh dưới đây, có thể chạy riêng trong Nullivance:

```powershell
lake build
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean DestructiveRecognitionValidation.lean
lake env lean CrossRecognitionValidation.lean
lake env lean CoupledRecognitionValidation.lean
```

Kết quả cục bộ: Lean 4.32.1, 11 kiểm thử cổng, 225 mô-đun, 3.224 tác vụ
build, 63/63 audit, 65/65 lệnh cổng mã 0; 295 đầu vào không đổi khi đối
chiếu lại. Kiểm toán thư viện: 10.005 khai báo, 93 cạnh native khớp danh sách
cũ. 32 định lý mới được in kiểu và kiểm tra, chỉ phụ thuộc tập con của
propext, Classical.choice, Quot.sound. Không thay ngoại lệ. Không bỏ trống
chứng minh hoặc thêm tiên đề. Gói có nguồn, log và bảng băm, không có cache
Mathlib hoặc lịch sử Git. Máy mới có thể cần mạng để lấy phụ thuộc.

- Biên bản: `output/lean-research/20261221T015710Z-bd08aab9/receipt.json`,
  SHA-256 `ed5f35b5d5f70e4c28b6c8786abe556a5e5a4b8cb426fb71901d702ce8b773b6`.
- `CoupledRecognitionValidation.lean.log` cùng thư mục, SHA-256
  `58a571f57ec1e1d163134d163c667e63360fab4e6d71234f2959ff6caa9ae481`.
- [Bản tự phản biện](../audits/DR-0200-referee-vi.md). Cổng nghiên cứu không
  thay thế phản biện độc lập, kiểm tra xuất bản hoặc thử nghiệm vật lý.
