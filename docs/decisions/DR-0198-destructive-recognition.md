# DR-0198 — Đo phá hủy có nhiễu: nhận biết Q của trạng thái ban đầu

Mốc nghiên cứu sau DR-0197, theo DR-0027, DR-0028 và câu hỏi I, §20 của
*Nền tảng của Nullivance*, R2. Không thay định nghĩa Q, khung sinh, phép nối,
hệ quả, định dạng dữ liệu hoặc danh sách ngoại lệ kiểm toán. Hai mô-đun nhập
bổ sung, không phụ thuộc vào thư mục PDF. Mã bên dưới lược tiền tố
`Nullivance.Recognition.Destructive`. Đọc `Alpha` trong tiền tố là tên mô-đun
con của nghiên cứu này, không phải biến cường độ.

## Tóm tắt kết quả

Một lần đo đọc **một số** rồi làm mất cả phía được đo. Không có bản sao,
hành động phục hồi hay truy vấn trực tiếp trạng thái ẩn. Với một họ trạng thái
có tương quan xác định dưới đây, phân loại Q ban đầu đúng với mọi nhiễu
được phép **khi và chỉ khi** k ≥ 2 và δ > 2ε. Không lịch cố định hữu hạn
nào làm được, kể cả không nhiễu. Trên toàn miền bỏ cam kết đầu vào, ngay cả
chiến lược thích nghi cũng không thể luôn đúng với thiết bị này.

Điểm rộng hơn: riêng với cơ chế xóa hai phía này, cho **bất kỳ** thuộc tính
nhị phân và tập khả năng ban đầu nào, nếu có cây thắng với ngân sách hữu hạn
thì có cây thắng với nhiều nhất hai lần đo. Tiêu chuẩn chính xác là một
điều kiện tách có lượng từ theo đúng thứ tự, không phải thử riêng từng cặp.

## 1. Phiếu nghĩa vụ và kiểm tra đối nghịch

- Đối tượng: cặp (x,s), với x là trạng thái gốc cần biết P(x), s là trạng
  thái hiện hành. Không thay P(x) bằng P(s) khi chuyển trạng thái.
- Đầu vào chiến lược: chỉ lịch sử phản hồi, mô hình, miền tiên nghiệm, k và
  cận sai số. Nhiễu được chọn tùy ý ở từng lần, không cần độc lập xác suất.
- Câu hỏi: còn bao nhiêu phép đo thì đủ? Có phải thay đổi phép đo theo phản
  hồi không? Từng cặp có thể phân biệt có đủ cho một chiến lược chung không?
- Bẫy: dừng khi k = 0; kết luận trên tập trống; đổi thứ tự lượng từ; hai
  khoảng đóng vừa chạm; đọc lại phía đã xóa; cho rằng đo nhiều sẽ khử nhiễu.
- Phạm vi: đúng tuyệt đối cho mọi đường chạy có thể dưới luật đã giả thiết.
  Không phải kết quả thống kê, kiểm nghiệm phần cứng hay lý thuyết nhận thức
  tổng quát. Số đo là chi phí truy vấn, không phải thời gian CPU.

## 2. Trò chơi với ngân sách hữu hạn

Xem [RecognitionDestructiveGame.lean](../../Nullivance/Nullivance/RecognitionDestructiveGame.lean).
Thiết bị M có quan hệ cho phép phản hồi R(s,a,y) luôn có ít nhất một y
với mỗi (s,a), và bước chuyển xác định T(s,a). Trạng thái s thực sự thay đổi.
Chuyển trạng thái không phụ thuộc giá trị nhiễu y trong mô hình này.

B là tập cặp (x,s), ban đầu B₀ = {(x,x) : D(x)}. Sau khi chọn a và nhận y:

    B[a,y] = {(x,T(s,a)) : (x,s) ∈ B và R(s,a,y)}.

Gọi U(B) là tồn tại một bit b đúng bằng P(x) cho mọi (x,s) thuộc B.
Chính sách có thể dừng sớm. Mỗi nút hỏi tiêu đúng một lượt và chọn nhánh
con theo y. Số nhánh có thể vô hạn khi y thực, **độ sâu** mới bị chặn.

    W(B,0)   ↔ U(B)
    W(B,k+1) ↔ U(B) hoặc (tồn tại a, với mọi y, W(B[a,y],k)).
    L(B,0)   ↔ không U(B)
    L(B,k+1) ↔ không U(B) và (với mọi a, tồn tại y, L(B[a,y],k)).

**Chứng minh.** `branch_iff` thay điều kiện đúng trên mọi đường của cây con
bằng điều kiện đúng trên B[a,y], qua đúng nhân chứng s của bước chuyển.
Quy nạp theo k (`win_iff`): lá tương đương U; với nút hỏi, một họ cây con
được ghép bằng lựa chọn cổ điển. Chiều đảo đọc các cây con của chính sách.
Phủ định từng bước cho `lose_iff`. Mỗi nút thua có nhân chứng khả thi
(`loss_feasible`), nên phản hồi dùng để chứng minh thất bại không phải dữ
liệu giả. Hai nhãn đối nghịch không thể cùng được bảo đảm tại một trạng
thái hiện hành, bằng quy nạp dùng tính toàn phần (`incompatible`).

Nếu B trống thì W đúng rỗng; điều này chỉ cho phép bỏ qua một nhánh không
thể tới. Muốn công nhận một phán quyết từ lịch sử nhập ngoài, cần thêm
B khác rỗng. Khi đó hai nhãn không cùng hợp lệ (`honest`). Đây không phải
bộ kiểm tra khả thi tổng quát cho miền vô hạn.

## 3. Thiết bị α/Θ không thể đặt lại

Xem [RecognitionDestructiveAlpha.lean](../../Nullivance/Nullivance/RecognitionDestructiveAlpha.lean).
Dùng đúng `scalarProbeFrame` một chiều. Viết mỗi phía là (α,θ) ∈ [0,1]².
Q(x) yêu cầu trên cả hai phía α = 0 **và** θ ≠ 1/2. Một thao tác đưa ra y
thực với |y − tín hiệu| ≤ ε rồi thay trọn phía vừa đọc bằng (0,1/2).
Phía kia không đổi. Không có lệnh sao chép, đặt lại hay quan sát phụ.

| Phép đo | Tín hiệu trước sai số | Phía bị xóa sau khi đọc |
|---|---|---|
| tag | θ thuận | thuận |
| power | α nghịch | nghịch |
| shape | θ nghịch | nghịch |

Tín hiệu bằng đầu ra hiệu dụng của các can thiệp DR-0028
(`Alpha.signal_eq`), **không** phải mặc định đọc thẳng Θ từ init. Thay phía
vừa đọc bằng trạng thái đã dùng là giả thiết động lực mới, khác với cả
việc giữ trạng thái tạm của DR-0028 lẫn việc khôi phục trạng thái gốc.
Đọc phía đã xóa vẫn tiêu một lượt; tín hiệu không nhiễu của nó đã biết.
Nhiễu không thay đổi quy tắc xóa. Biến δ không đi vào phản hồi của thiết bị.

### Dạng chuẩn hai lượt cho mọi thuộc tính

Cho B bất kỳ và cây t thắng đối với P. Ta xây `compress t` đọc tag một
lần, thu y, rồi tùy y chỉ chọn power hoặc shape một lần, thu z.

1. Duyệt t trong mô phỏng. Ở lần tag đầu dùng y, ở các lần tag sau dùng
   1/2, giá trị chính xác của phía đã xóa. Tại nút đầu tiên định đọc phía
   nghịch, chọn đúng phép nút ấy yêu cầu. Nếu t đã dừng thì bỏ qua z.
2. Dùng z ở nút ấy. Sau đó phía nghịch đã bị xóa, mọi lần đọc nó được mô
   phỏng bằng giá trị chính xác của trạng thái đã dùng. Nếu t hỏi tag lần
   đầu **sau** z, y vẫn hợp lệ vì đọc phía nghịch không thay đổi phía thuận.
3. Trả nhãn của lá t đi tới. Mọi phản hồi mô phỏng đều được phép, kể cả
   khi ε > 0 vì nhiễu bằng 0 được phép. t đúng trên mọi đường nên đúng
   trên đường này. Đây là chứng minh bảo toàn tính đúng, không phải khôi
   phục trạng thái hoặc tái hiện chính xác lịch sử ngẫu nhiên của t.

Quy nạp trên phần sau nút đọc phía nghịch cho `finish_ok`; quy nạp trên
phần trước cho `reduce_ok`; ghép lại cho `compress_safe`. Phép rút gọn có
thể tốn **thêm** lượt nếu t đã dừng ở 0 hoặc 1; nó là cận trên 2 chứ không
phải thuật toán luôn giảm chi phí. Chỉ tính số lần đo, không tính duyệt cây.

### Điều kiện cần và đủ không phụ thuộc ngân sách sau lượt thứ hai

Với từng số đo y của tag, giữ Bᵧ = {(x,s) ∈ B : |y − θ thuận(s)| ≤ ε}.
Với b là power hoặc shape, viết v_b(s) cho tín hiệu phía nghịch.
Khi đó `Alpha.separator_iff` cho:

    Tồn tại một ngân sách hữu hạn và một chiến lược thắng
    ⇔ với mọi y, tồn tại b sao cho với mọi (x,s),(x′,s′) thuộc Bᵧ,
       nếu P(x) đúng và P(x′) sai thì |v_b(s) − v_b(s′)| > 2ε.

**Cần.** Dùng dạng chuẩn. Nếu một cặp vi phạm, trung điểm của hai tín hiệu
là z được phép cho cả hai. Cùng y và z buộc cây trả cùng nhãn, mâu thuẫn.
**Đủ.** Chọn một b như trên theo y. Trả đúng nếu có cặp còn phù hợp có nhãn
đúng và có thể sinh z. Nguồn thực có nhãn đúng tự làm chứng; một nguồn có
nhãn sai không thể có chung z với nhân chứng vì bất đẳng thức tam giác.

Lựa chọn b phải **dùng chung** cho mọi cặp còn lại, không đòi b là duy nhất.
Đổi thứ tự thành “với mỗi cặp có b” là sai. Phép chọn và tìm nhân chứng
trên miền tùy ý là tồn tại toán học; chưa có thuật toán quyết định cho mọi B.

## 4. Một miền liên tục buộc phải đo thích nghi

Đây là **giả thiết về dữ liệu**, không phải định luật được suy ra từ α/Θ.
Cho 0 < δ ≤ 1/2 và ε ≥ 0. Giả sử α thuận = 0. Miền D là hợp hai lớp:

| Lớp | Dấu hiệu phía thuận | Cam kết phía nghịch |
|---|---|---|
| Thấp | θ thuận ≤ 1/2 − δ | θ nghịch ≠ 1/2; α nghịch = 0 hoặc ≥ δ |
| Cao | θ thuận ≥ 1/2 + δ | α nghịch = 0; θ nghịch = 1/2 hoặc cách 1/2 ít nhất δ |

Vì phía thuận luôn quasivant, trong lớp thấp chỉ cần biết α nghịch có bằng
0 không; trong lớp cao chỉ cần biết θ nghịch có khác 1/2 không. Lớp không
được đưa trực tiếp cho chiến lược. Các số thực trong hai lớp không nhất
thiết nằm trên lưới hữu hạn.

### Định lý ngân sách sắc

`Alpha.exact_budget`: tồn tại cây thắng trên D ở độ sâu tối đa k khi và chỉ
khi **k ≥ 2 và 2ε < δ**. Tại dấu bằng không có bảo đảm.

**Chiều đủ** (`strategy_wins`). Đọc tag, thu y.

- Nếu y < 1/2, chọn power, thu z. Trả có Q khi z < δ/2.
- Nếu y ≥ 1/2, chọn shape, thu z. Trả có Q khi |z − 1/2| > δ/2.

Do ε < δ/2, y xác định lớp. Ở nhánh đầu, cường độ 0 cho z ≤ ε, còn
cường độ ≥ δ cho z ≥ δ − ε. Ở nhánh sau, trung tính cho độ lệch ≤ ε,
còn khác trung tính trong lớp cao cho độ lệch ≥ δ − ε. Các so sánh đều
bảo toàn nhãn. Sau hai lượt, **cả hai phía đều đã bị xóa**; điều biết
được nói về Q ban đầu, không phải Q của trạng thái cuối.

**Chiều cần.** Dùng bốn trạng thái dưới đây. Bảng ghi chính xác các nhân
chứng trong `witnesses`, không phải toàn bộ D.

| Nguồn | (α,θ) thuận | (α,θ) nghịch | Q gốc |
|---|---|---|---|
| A | (0,0) | (0,0) | có |
| B | (0,0) | (1,0) | không |
| C | (0,1) | (0,1/2 − δ) | có |
| D′ | (0,1) | (0,1/2) | không |

Mỗi cặp A/B hay C/D′ có thể cùng trả lời mọi lần hỏi tag. Ở lần đầu
đọc phía nghịch, nếu hai tín hiệu cách nhau không quá 2ε, chọn trung điểm
làm phản hồi chung. Sau đó trạng thái hiện tại của cặp trùng nhau, không
có phép đo nào bù lại được (`required`, `incompatible`). Cặp C/D′ buộc
δ > 2ε, kể cả cho cây tùy ý (`adaptive_requires`, `gap_necessary`).

A/B buộc lần đầu đọc phía nghịch là power, C/D′ lại buộc nó là shape.
Vậy **không có lịch cố định hữu hạn nào thắng** (`fixed_requires`,
`no_fixed`), kể cả cho phép dừng sớm và chọn nhãn tùy phản hồi. Mọi cây
sâu tối đa một đều có lịch cố định nên cần ít nhất hai lượt
(`budget_necessary`). Nếu bỏ cam kết tương quan, cho cả hai cặp dùng chung
phía thuận (0,0). Lúc này cả tag cũng không giúp chọn nhánh: `blocked`
và `unrestricted` loại mọi cây hữu hạn trên toàn miền, ngay cả khi ε = 0.

**Ví dụ.** Với δ = 1/4, ε = 1/10 và k = 2, y = 1/4 chọn power; z = 1/10
cho Q đúng, z = 3/20 cho Q sai. Với y = 3/4 chọn shape; z = 7/20 cho Q
đúng, z = 3/5 cho Q sai. Nếu ε = 1/8, cặp C/D′ có thể cùng trả 3/8 khi
đo shape. Thêm bao nhiêu lượt hữu hạn cũng không loại bỏ được sự nhập nhằng.

## 5. Giao diện tính được và giới hạn

Trong không gian tên `Nullivance.Recognition.Destructive.Alpha`:

- `check k δ ε` dùng số hữu tỉ cho δ, ε. Kết quả `none` nếu tham số
  không hợp lệ, `some false` nếu không có cây bảo đảm thắng cho mọi nguồn
  trong D, `some true` nếu có. Xem `check_invalid`, `check_exact`.
- Sau `some true`, lấy một số đọc tag y. `choose y` cho tên phép đo kế.
  Đọc z bằng đúng phép ấy. `answer δ y z` cho nhãn Q ban đầu.
  `rational_correct` liên kết nhãn tính được với ngữ nghĩa thực, với ba
  điều kiện: s thuộc D, y khớp phép đo đầu và z khớp phép đo đã chọn trên
  trạng thái sau xóa. Không có thao tác đọc trực tiếp s trong bộ điều khiển.
- `check` không kiểm tra lời cam kết miền D của một nguồn thực; `answer`
  không tự phát hiện bản ghi giả, không nhất quán hoặc sai kênh. Không được
  coi bit trả về như chứng nhận lịch sử nhập từ ngoài nếu thiếu giả thiết.
  Bộ điều khiển hữu tỉ áp dụng khi số đo được cung cấp dưới dạng hữu tỉ và
  đã thỏa cận thực; không giả định làm tròn không mất thông tin.
- Tính tối ưu chỉ cho **số lượt đo tệ nhất** của giao thức. Không có định lý
  về thời gian máy, chi phí bit của phân số, hay kích thước bộ nhớ ở đây.

Để thử sau khi xây thư viện, dùng các lệnh Lean sau trong môi trường dự án:

```lean
import Nullivance.RecognitionDestructiveAlpha
open Nullivance.Recognition.Destructive.Alpha
#eval check 2 (1/4) (1/10)      -- some true
#eval check 200 (1/4) (1/8)    -- some false
#eval choose (1/4)              -- power
#eval answer (1/4) (1/4) (1/10) -- true
#eval choose (3/4)              -- shape
#eval answer (1/4) (3/4) (3/5)  -- false
```

## 6. Đối chiếu và giới hạn tính mới

Trò chơi thông tin không đầy đủ và chiến lược dựa trên quan sát có văn liệu
riêng, ví dụ [Chatterjee, Doyen, Henzinger & Raskin](https://arxiv.org/abs/0706.2619).
Mục tiêu ở đây là nhãn trạng thái **ban đầu** trong ngân sách chặn, không
phải điều kiện thắng omega-chính quy tổng quát. Xem thêm
[Sontag, §6.1, Ví dụ 6.1.7](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf#page=278)
về thí nghiệm tùy cặp và thí nghiệm chung, và
[Hierons et al., §3](https://www.site.uottawa.ca/~ural/publications/C-08-SAC-SE.pdf#page=3)
về cây phân biệt thích nghi. Không nhận quyền ưu tiên cho các nguyên lý này.

So với R2, phần bổ sung là luật xóa cụ thể trên GenState, dạng chuẩn,
tiêu chuẩn tách và cận sắc cho D, với bằng chứng máy kiểm tra. Không suy ra
mọi động lực α/Θ cần hai lần đo. Nếu một phép đo làm cả phía chưa đọc thay
đổi, mô phỏng trong `compress_safe` cần được chứng minh lại. Hướng tiếp
theo: cho phép tác động chéo có tham số, tìm trường hợp bắt buộc trên hai
lượt và trường hợp mất hẳn khả năng nhận biết.

## 7. Tái lập

Từ gốc dự án trên nguồn cơ sở `5d5b735` cộng các tệp DR-0198, giữ LF,
dùng Lean do `Nullivance/lean-toolchain` chỉ định. Không cần bản PDF R2.

```powershell
python -B scripts/Test-LeanResearchGate.py
python -B scripts/Test-DestructiveRecognition.py
python -B scripts/Verify-LeanResearch.py --jobs 5
```

Lệnh cuối gồm `lake build` và các tệp kiểm toán cấp cao nhất. Có thể kiểm
tra riêng từ thư mục Nullivance:

```powershell
lake build
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean DestructiveRecognitionValidation.lean
```

Bộ kiểm thử độc lập dùng đơn vị 1/8, lấy các đầu mút và điểm giữa mọi ô
của các khoảng phản hồi để duyệt các nhánh có thể trên họ hữu hạn. Mỗi
điểm trong cùng một ô mở cho cùng tập khả năng; các đầu mút xét riêng.
So tìm kiếm với tiêu chuẩn tách trên 8 trạng thái, mỗi trạng thái vắng mặt
hoặc có một trong hai nhãn tùy ý: (3^8 − 1) × 4 = 26.240 trường hợp,
mỗi trường hợp ở độ sâu 2 và 3. Kiểm tra thêm 100 bộ tham số và 2.420 lịch
cố định dài 0–4 trên họ bốn nhân chứng. Đây là kiểm tra chéo, không phải
chứng minh bằng vét cạn cho trường hợp liên tục.

### Biên bản kiểm tra

- Gốc Git F: `5d5b735b8ad399bb55355f356af332278e081cbf` cộng hai mô-đun,
  hai dòng import, audit, phép kiểm tra Python và bản ghi này. Không áp dụng tự
  động lên kho C, không thay bản thảo R2 hoặc tài liệu đã công bố.
- Lean 4.32.1. `Test-LeanResearchGate.py`: 11 kiểm thử, mã 0.
  `Test-DestructiveRecognition.py`: mã 0, kết quả như §7; SHA-256
  `24236f8ca5ae052f033250e24443fa92675a2fd74aafd3a36490707e5bec5281`.
  Sáu lệnh #eval của §5 trong `output/DR-0198/Example.lean` đã chạy với mã 0.
- `DestructiveRecognitionValidation.lean`: 14 ví dụ hữu tỉ, 30 khai báo
  được in kiểu và kiểm toán. Không có phụ thuộc ngoài tập con của propext,
  Classical.choice, Quot.sound trong 30 khai báo này. Đây không phải tuyên bố
  rằng mọi định lý cũ của toàn kho chỉ dùng ba tiên đề đó.
- Gói tái lập cục bộ: `output/DR-0198/DR-0198-reproduction.zip`. Giải nén
  vào thư mục mới, chạy các lệnh §7 từ thư mục có `scripts`. Đã kèm các đầu
  vào cổng, không kèm Mathlib đã biên dịch. Có thể cần mạng để lấy toolchain
  và các gói theo manifest. `SHA256SUMS.txt` đối chiếu nội dung, không phải
  chữ ký của tác giả. Không phải bản sao đầy đủ lịch sử kho hay gói công bố.
- Cổng nghiên cứu `Verify-LeanResearch.py --jobs 5` trả mã 0. 220 mô-đun
  đạt điều kiện nhập; 61/61 tệp kiểm toán qua; 63/63 lệnh mã 0 gồm
  `lake build` (3.219 tác vụ), `ResearchValidation.lean`,
  `RecognitionValidation.lean` và `DestructiveRecognitionValidation.lean`.
  Toàn bộ 288 đầu vào cổng không thay đổi giữa hai lần băm.
- Biên bản `output/lean-research/20261221T005919Z-a3ec0e03/receipt.json`,
  SHA-256 `f0aeeeaedf51113c0eee687defb02c66fb53e947de62005e2a13c1bd51941fa9`.
  Nhật ký `DestructiveRecognitionValidation.lean.log` trong cùng thư mục,
  SHA-256 `999dd61eaefd8bde4010942f467090b60507fc823801bb4d4ab4e7af39adf874`.
