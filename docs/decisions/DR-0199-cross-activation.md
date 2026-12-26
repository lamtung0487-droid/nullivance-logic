# DR-0199 — Khi phép đo làm biến đổi phía chưa đọc

**Câu hỏi.** Một lần đo không cho thêm thông tin trực tiếp có đáng thực hiện
không? Có. Với thiết bị dưới đây, sau lần đọc đầu tiên, mỗi lần đọc thêm
phía thuận đều có cùng tín hiệu 1/2. Tuy nhiên, mỗi lần ấy cũng biến đổi
phía nghịch. Hệ quả có thể là nhận biết chắc chắn sau đúng 6 lần đo, hay
không có cách nào bảo đảm nhận biết, dù cho bao nhiêu lượt hữu hạn.

Đây là kết quả có điều kiện cho một họ thiết bị đề xuất trên khung vô hướng,
không phải quy luật vật lý. Không sửa Q, α, Θ, ngữ nghĩa lõi, hoặc tiên đề.
Dùng lại trò chơi và phép dò của [DR-0198](DR-0198-destructive-recognition.md),
theo tiêu chí phân biệt của [DR-0027](DR-0027-recognition-observability-boundary.md).
Các định lý mới thuộc `Nullivance.Recognition.Destructive.Cross`:
[mô hình và chứng minh](../../Nullivance/Nullivance/RecognitionCrossActivation.lean),
[tìm kiếm](../../Nullivance/Nullivance/RecognitionCrossSearch.lean),
[kiểm toán](../../Nullivance/CrossRecognitionValidation.lean).

## Phiếu nghĩa vụ

- Thuộc tính: Q của **mẫu ban đầu**, không phải Q sau can thiệp.
- Đầu vào: miền tiên nghiệm, hai luật đã biết, biên độ δ, cận nhiễu ε,
  ngân sách k. Trong khi đo chỉ thấy các phản hồi, không thấy trạng thái ẩn.
- Mục tiêu: cần và đủ cho thắng trong k lượt, tối ưu thích nghi, tiêu chuẩn
  thất bại với mọi ngân sách hữu hạn, và tìm kiếm hữu tỉ có kiểm chứng.
- Phản ví dụ cần loại: đo nghịch ngay; đo khi hai khoảng chỉ vừa chạm;
  suy từ thất bại trong k lượt thành thất bại vĩnh viễn; coi một chặn trên
  nhất thiết phải là điểm đạt được; giả định hai lần đo vẫn luôn đủ.
- Ranh giới: không có bản sao, đặt lại, thông tin phụ, xác suất hoặc phép
  truy vấn trực tiếp Q. Mọi phản hồi hợp lệ đều phải cho kết quả đúng.

## 1. Mô hình

Viết mỗi phía là (α,θ) trong hình vuông đơn vị, θ là tọa độ duy nhất
của Θ. Đặt a = α⁻, d = |θ⁻ − 1/2|. Theo `Alpha.scalarQ`, Q đòi hỏi cả
hai phía có cường độ bằng 0 và cấu trúc khác trung tính. Các dấu thuận,
nghịch là hai phía của trạng thái sinh, không phải hai câu trả lời Boolean.

**Miền ban đầu** (`prior`): 0 < δ ≤ 1/2, ε ≥ 0, α⁺ = 0. Một trong hai hàng:

| Nhánh | θ⁺ | Điều kiện phía nghịch | Q ban đầu |
|---|---:|---|---|
| A | 0 | d ≠ 0, a = 0 hoặc a ≥ δ | a = 0 |
| D | 1 | a = 0, d = 0 hoặc d ≥ δ | d ≠ 0 |

Đây là miền liên tục có tương quan. Hai nhãn định tuyến được cố định ở
hai cực, hẹp hơn DR-0198. Lý do: tách nhiễu trên nhãn khỏi quá trình
khuếch đại tín hiệu. Không suy kết quả cho nhãn tùy ý gần 1/2.

**Một lượt:** đọc tín hiệu v với phản hồi thực y thỏa |y − v| ≤ ε, sau đó
chuyển trạng thái theo hành động, độc lập với sai số. Không cắt y về [0,1].
Sai số có thể thay đổi và đối nghịch tại từng bước. Tín hiệu theo
`Alpha.signal_eq` của DR-0198; chuyển trạng thái là giả thiết mới.

| Hành động | v trước chuyển | Sau chuyển |
|---|---|---|
| tag | θ⁺ | thuận := (0,1/2); nghịch := (F(a), 1/2 − G(d)) |
| power | a | đặt cả hai phía về (0,1/2) |
| shape | θ⁻ | đặt cả hai phía về (0,1/2) |

F, G là các hàm thực không giảm, giữ 0 và bị chặn trên bởi 1/2
(`Law`, `Link`). Vậy ảnh của đầu vào không âm thuộc [0,1/2]. Không đòi
liên tục, khả nghịch hay tăng nghiêm ngặt. Các xung tag sau lần đầu vẫn
có tác động dù phía thuận đã trung tính. Đây là điều kiện quan trọng của
thiết bị, không suy ra từ phép chiếu tĩnh của hệ logic.

Theo `dist_pulse` và quy nạp `pulses`, sau t xung tag ta có
aₜ = Fᵗ(a₀), dₜ = Gᵗ(d₀), lũy thừa chỉ **lặp hàm**. Dấu lệch ban đầu
có thể mất, nhưng không cần dấu đó để xác định Q trên miền đã nêu.
Việc xóa phía thuận khiến Q hiện hành sai ngay sau xung đầu, kể cả
khi Q ban đầu đúng. Các nhãn trong `Correct` luôn chỉ trạng thái gốc.

## 2. Thời điểm kích hoạt và chi phí đo tối thiểu

Gọi t(L) là số nguyên **dương** nhỏ nhất sao cho Lᵗ(δ) > 2ε, hoặc ∞ nếu
không có. Một nhánh được gọi là kích hoạt tại lượt t nếu ngay sau t xung
có thể đọc một lần để tách chắc hai nhãn trong nhánh đó. Không nói rằng
thông tin về trạng thái gốc được tạo từ hư vô. Tín hiệu có sẵn ở trạng thái
ẩn, nhưng độ tách lúc trước có thể không đủ so với nhiễu.

**Định lý** (`exact_budget`, `minimum`). Có chiến lược thích nghi đúng
trong k lượt khi và chỉ khi cả hai nhánh có một thời điểm như vậy trước
lượt k. Ngân sách tệ nhất tối thiểu là

    K = 1 + max(t(F), t(G)).

Trong Lean, `Hit r L n` đánh số từ 0: đã dùng 1+n xung, còn phải dùng
1 lượt đọc cuối. Vì thế `First` trả i,j thì K = max(i,j)+2.
Hai nhánh được phép đọc vào **hai thời điểm khác nhau**.

**Đủ.** Khi đạt ngưỡng, 2ε < 1/2, nên phản hồi y đầu tiên dưới 1/2 đúng
cho nhánh A và trên 1/2 đúng cho nhánh D. Chiến lược `plan`:

1. Đọc tag. Nếu y < 1/2 thì dùng F, ngược lại dùng G.
2. Thực hiện thêm t(L)−1 lần tag, bỏ qua các phản hồi này.
3. Nhánh A đọc power, trả đúng khi z ≤ ε. Nhánh D đọc shape,
   trả đúng khi |z − 1/2| > ε.

Số 0 vẫn bằng 0; mọi giá trị khác 0 trong tọa độ cần tách ban đầu
ít nhất là δ, nên sau t xung ít nhất là Lᵗ(δ) theo `orbit_mono`.
Bất đẳng thức tam giác cho hai miền phản hồi rời nhau. `wait_ok`,
`arm_ok`, `plan_ok` chứng minh kết luận cho mọi phản hồi hợp lệ,
kể cả khi một nhánh kết thúc sớm.

**Cần.** Xét bốn mẫu của `pairs`; thứ tự trong mỗi cặp là Q đúng rồi sai:

| Cặp | θ⁺ | (α⁻,θ⁻) đúng | (α⁻,θ⁻) sai |
|---|---:|---|---|
| A | 0 | (0,0) | (δ,0) |
| D | 1 | (0,1/2−δ) | (0,1/2) |

Không thể dừng ngay. Nếu đọc power trước thì cặp D cùng trả 0 và bị xóa;
nếu đọc shape trước thì cặp A cùng trả 0 và bị xóa (`must_tag`).
Bên trong mỗi cặp, đối thủ luôn có thể trả tín hiệu tag chính xác chung
(`advance`). Theo quy nạp trên cây quyết định hữu hạn (`necessary`),
phải có lượt đọc nghịch. Khi chênh lệch v₁,v₂ không quá 2ε, trung điểm
là phản hồi hợp lệ chung. Hai mẫu sau đó giống nhau mà vẫn đòi hai nhãn
trái nhau, mâu thuẫn với `incompatible` của DR-0198 (`terminal`).
Điều này bao gồm **dấu bằng**. Sau t xung, các độ lệch power, shape
của cặp A lần lượt là (Fᵗ(δ),0), của D là (0,Gᵗ(δ)) theo `gaps`.
Do đó mỗi nhánh bắt buộc đạt ngưỡng chặt trước lượt cuối. Chứng minh lấy
một đường bất lợi cho từng cặp, không giả định chiến lược đã cố định lịch.

**Thích nghi là cần thiết.** Lượt đọc nghịch đầu tiên của mọi lịch cố định
phải đồng thời là power cho A và shape cho D. `fixed_obstruction` và
`no_fixed` loại cả lịch cho phép dừng sớm, cho mọi ngân sách, kể cả ε = 0.
Không phải từng phản hồi đều cần thiết; ở chiến lược tối ưu, chỉ phản hồi
đầu quyết định nhánh, phản hồi cuối cho kết luận.

## 3. Hai nghĩa của mất thông tin

**Nhập trạng thái.** `collapse` chứng minh cặp A có cùng trạng thái sau
xung bắt buộc đầu tiên đúng khi F(δ) = 0, tương tự D với G(δ) = 0.
Khi đó ngay cả loại hết nhiễu cũng không cứu được: phản hồi tag có thể
giống nhau, sau đó mọi thí nghiệm tiếp theo đều từ cùng trạng thái.
Ngược lại, nếu ε = 0 và cả hai ảnh đều dương thì hai lượt đã đủ
(`noiseless`, `exact_budget`). Đây là phát biểu về hai cặp nhân chứng và
nhận biết Q trên miền đã cho, không phải tính đơn ánh toàn bộ ánh xạ.

**Khác nhau nhưng không tách chắc được.** Với L = F hoặc G, xét một b ≤ 2ε
thỏa một trong hai điều kiện:

- Đóng: L(δ) ≤ b và L(b) ≤ b.
- Mở: L(δ) < b và mọi x < b đều có L(x) < b.

Theo `barrier_iff` và `permanent`, **không chiến lược nào thắng với bất kỳ
ngân sách hữu hạn nào** khi và chỉ khi ít nhất một luật có một cận như vậy.
Không đồng nhất với xóa vật lý. Ví dụ L(x) = min(1/2,x), δ = 2ε > 0:
tín hiệu vẫn khác, nhưng khoảng phản hồi chạm nhau mãi.

Chứng minh: mỗi miền chặn bất biến giữ toàn bộ quỹ đạo từ xung thứ nhất
bên dưới hoặc tại ngưỡng. Ngược lại, nếu không vượt ngưỡng, lấy b là
supremum của tập không rỗng {Lᵗ(δ) : t ≥ 1}. Nếu b thuộc tập, bước tiếp
cũng thuộc tập nên L(b) ≤ b. Nếu không, với x < b chọn một phần tử
quỹ đạo lớn hơn x. Tính không giảm cho L(x) không lớn hơn phần tử kế
tiếp, vẫn nhỏ hơn b. Nếu cả hai luật đều có lần vượt, lấy ngân sách bằng
một cộng thời điểm muộn hơn, mâu thuẫn với thất bại mọi ngân sách.

**Phản ví dụ chỉ dùng cận đóng** (`open_only`). δ = ε = 1/8, L(x) = 0
nếu x ≤ 0, bằng (x + 1/4)/2 nếu 0 < x < 1/4, bằng 1/2 nếu x ≥ 1/4.
Lần đầu được 3/16. Mọi giá trị sau đó vẫn dưới 1/4; tại chính 1/4
hàm nhảy lên 1/2. Không có b từ 3/16 đến 1/4 với L(b) ≤ b.
Không được thế supremum vào hàm như thể đã có giả thiết liên tục.

## 4. Không có hằng số chung cho số lượt

Chọn F = G = H với H(x) = min(1/2,2x), ε = 1/8 và δₙ = 1/(4·2ⁿ).
`tiny` định nghĩa δ₀ = 1/4, δₙ₊₁ = δₙ/2. Khi n = 0, một xung đưa
δ₀ đến 1/2 > 2ε. Từ δₙ₊₁, xung đầu đưa về δₙ ≤ 2ε, rồi lặp lại
bài toán trước. Quy nạp (`delay`, `arbitrary_budget`) cho K = n+2.
**Thiết bị và nhiễu không đổi**, miền tiên nghiệm thay đổi theo n. Đây
không phải một miền duy nhất có ngân sách tối thiểu vừa hữu hạn vừa vô hạn.

Ví dụ δ = 1/64, ε = 1/8; bảng dùng độ lệch của cặp khó nhất:

| Xung tag đã dùng | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Độ lệch | 1/64 | 1/32 | 1/16 | 1/8 | 1/4 | 1/2 |
| Vượt 2ε? | chưa | chưa | chưa | chưa | chạm | có |

Sau 4 xung, power có thể cùng trả 1/8 khi a là 0 hoặc 1/4. Đọc lúc
đó có thể làm mất cơ hội vĩnh viễn. Sau 5 xung, power cho hai miền
[−1/8,1/8] và [3/8,5/8]. Shape cho hai miền tương ứng theo chiều
ngược lại. Lượt thứ 6 mới đọc nghịch. Thay G bằng H ∘ H, nhánh D chỉ
cần 3 xung và 1 lần đọc, trong khi nhánh A vẫn cần 6 lượt tổng cộng.

## 5. Tìm kiếm và giới hạn

`scan` lặp luật hữu tỉ tối đa k−1 lần (trừ tự nhiên), dừng khi vượt 2ε.
`search` tìm nhánh A trước, rồi D nếu cần. `scan_spec` chứng minh tính
đầu tiên bằng quy nạp trên số lần thử. `search_spec` nối trực tiếp kết quả
với trò chơi thực: `some (i,j)` cho hai số xung **bổ sung**, lịch đạt được
và ngân sách tối ưu; `none` chứng minh thua với **k hiện có**, không khẳng
định thất bại ở k lớn hơn. Phải cung cấp tham số hợp lệ của `Setting`
và chứng minh luật hữu tỉ khớp luật thực trên đầu vào hữu tỉ (`Models`).
`twice_models` cung cấp cầu nối cho H. Đây không phải bộ xác thực tham số
hay kiểm tra dữ liệu lịch sử ngoài. Từ mã đệ quy, nhiều nhất 2·max(k−1,0)
lần tính luật trong tìm kiếm; cận này là phân tích đọc mã, không phải
định lý về CPU, bit, hay bộ nhớ. Định lý chi phí Lean đếm **lượt đo**.

Không có thuật toán ở đây quyết định tồn tại cận bất biến cho mọi hàm
thực tùy ý. Không kết luận cho nhiễu trong chính bước chuyển, nhãn tùy ý,
hai tọa độ tương tác với nhau trong cùng một phía, hay đọc nghịch không
phá hủy. Câu hỏi kế tiếp: nếu xung tác động lên cả a và d qua một hàm
hai biến và phản hồi phụ thuộc trạng thái, còn có thể rút bài toán về hai
thời điểm vượt ngưỡng hay không? Chưa đánh giá ưu tiên khoa học; xem văn
liệu nền về trò chơi quan sát không đầy đủ và thí nghiệm thích nghi trong
DR-0198 §6.

## 6. Tái lập và bằng chứng

Nguồn cục bộ F trên Git `5d5b735b8ad399bb55355f356af332278e081cbf` cộng
DR-0198 và DR-0199; chỉ lấy commit nền sẽ **thiếu** hai mốc này. Giải nén
`output/DR-0199/DR-0199-reproduction.zip` vào thư mục mới hoặc dùng cây
đầu vào khớp receipt, chạy từ gốc:

```powershell
python -B scripts/Test-LeanResearchGate.py
python -B scripts/Test-CrossActivation.py
python -B scripts/Verify-LeanResearch.py --jobs 5
```

Cổng cuối chạy trong Nullivance, gồm cả các lệnh có thể lặp riêng tại đó:

```powershell
lake build
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean DestructiveRecognitionValidation.lean
lake env lean CrossRecognitionValidation.lean
```

- Lean 4.32.1, 11 kiểm thử của cổng qua. Build 3.221 tác vụ, 222 mô-đun
  được bao phủ; 62/62 audit qua, 64/64 lệnh mã 0. Cổng đối chiếu 291
  đầu vào trước và sau. `LibraryTrustValidation` kiểm 9.887 khai báo,
  93 cạnh phụ thuộc native lịch sử khớp danh sách cũ, không đổi ngoại lệ.
- Audit mới: 31 định lý in kiểu và phụ thuộc, chỉ propext, Classical.choice,
  Quot.sound; 10 ví dụ bằng norm_num, hai #eval ra some (4,4) và some (4,2).
  Không dùng lỗ chứng minh, tiên đề bổ sung hay native_decide ở phần mới.
- Biên bản `output/lean-research/20261221T013409Z-0a3b307f/receipt.json`,
  SHA-256 `352fa0e11aebfdbc6820b51c6a138b54f87a3fa5ad063c7bc1d67d20d12136f7`.
  Nhật ký `CrossRecognitionValidation.lean.log` cùng thư mục có SHA-256
  `16956aced47fcf08128e072e5f8ece850b282a45cf7375373cd9302a1298d1a0`.
- [Đối chứng độc lập](../../scripts/Test-CrossActivation.py), mã 0, SHA-256
  `aa2d79e44c08e4411b6e60d1b2aa194a071814ed6a3fb499e9f3c01fab54ae5e`.
  Trên lưới 1/16, dùng 8 giá trị δ, 6 mức nhiễu, 7×7 cặp luật. Mỗi bài
  toán duyệt trò chơi với ba hành động và phân hoạch phản hồi tại mọi đầu
  mút, cùng một điểm giữa mỗi khoảng mở, giữ nhãn gốc. So với thời điểm
  vượt ngưỡng trong 2.352 trò chơi, ngân sách 0–8, khớp 21.168/21.168.
  Tập mẫu hữu hạn có cả bốn nhân chứng. Không dùng thử nghiệm thay cho
  chứng minh trên miền thực.
- Gói chứa các tệp đầu vào của cổng, log, báo cáo và bảng SHA-256; không
  chứa Mathlib đã biên dịch hay toàn bộ lịch sử Git. Máy mới có thể cần
  tải đúng toolchain và phụ thuộc theo manifest. Không phải gói phát hành.
