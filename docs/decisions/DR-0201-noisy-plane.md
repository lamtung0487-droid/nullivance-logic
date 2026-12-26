# DR-0201 — Hai tọa độ tự do, hai nguồn sai số, hai yêu cầu bảo toàn

## Câu hỏi và kết quả

Có thể vẫn chắc chắn về Q ban đầu nếu phép đo vừa đọc sai vừa làm lệch trạng
thái tiếp theo không? **Có, nhưng phải phân biệt hai mục tiêu**: giữ nhãn Q
và giữ sự phân biệt của mọi mẫu. Ở ví dụ trộn hai chiều (§6), đúng 4 lượt
là đủ và cần cho Q. Không ngân sách hữu hạn nào vừa nhận biết Q vừa giữ được
mọi mẫu phân biệt. Đó là hai định lý về cùng một thiết bị và cùng tham số.

- Lớp cơ sở: khuếch đại và đổi cổng, có tiêu chuẩn cần và đủ cho mọi ngân
  sách, kể cả hai đòi hỏi bảo toàn. Bộ kiểm tra hữu tỉ được chứng minh đúng.
- Lớp trộn đồng thời: cả hai đầu ra dùng cả hai đầu vào. Có cận đủ, cận cần
  khi sai số quá trình đủ lớn so với độ trộn, và trường hợp khớp cận. Không
  kết luận cần và đủ tổng quát cho lớp trộn.

Dùng `Alpha.State`, `Alpha.scalarQ`, `Policy` của DR-0198. Khác với
[DR-0200](DR-0200-coupled-steering.md), bước chuyển là quan hệ, không phải
hàm xác định. Không sửa tiên đề, Q, ngữ nghĩa chứng cứ hoặc các mô-đun cũ.
Tiền tố Lean: `Nullivance.Recognition.Destructive.Plane`.

## 1. Phiếu nghĩa vụ và mô hình

Cần tính đúng Q của mẫu ban đầu, không phải Q hiện tại, với **mọi** sai số
được phép. Không quan sát nhiễu hay trạng thái thật, không đặt lại, sao chép
hoặc dừng thời gian để đọc hai tọa độ. Đối chứng: k=0,1; tín hiệu chạm biên;
một thời điểm rõ; chờ quá lâu; hai mẫu gần nhau ở cổng chưa đọc; miền chỉ
còn hai mức; phép trộn suy biến. Các điều kiện về thiết bị là giả thiết
nghiên cứu, không phải hệ quả mặc định của logic và chưa có kiểm nghiệm vật lý.

[RecognitionPlane.lean](../../Nullivance/Nullivance/RecognitionPlane.lean).
Đặt C = 1/2, s = (a,b) ∈ [0,C]². Nhúng vào GenState vô hướng bằng phía thuận
(0,0), phía nghịch (α,θ) = (a,C−b), θ là tọa độ duy nhất của Θ. Đây là
nhúng đơn ánh (`embed_inj`). Không có biến thời gian ẩn trong mẫu.
Ban đầu, **mỗi** tọa độ thuộc {0} ∪ [δ,C], 0 < δ ≤ C. Không ràng buộc
tọa độ này theo tọa độ kia. Khi δ < C, miền chứa hình vuông diện tích dương.
Theo `Alpha.scalarQ` và `target_iff`:

    Q(s₀) ⇔ a₀ = 0 và b₀ ≠ 0.

Ba mẫu (0,δ), (0,0), (δ,δ) lần lượt có nhãn đúng, sai, sai. Không một
tọa độ nào tự nó quyết định Q. Không khẳng định cả hai lớp Q đều có nội
điểm: Q đúng đòi a = 0, nên nằm trên biên.

Chọn cổng q trước khi đọc: 0 đọc a, 1 đọc b. Quan sát b tương đương lấy
C trừ phản hồi θ, chỉ đảo dấu sai số. Tại thời điểm n (đếm từ 0):

1. Nhận y thực với |y−s[q]| ≤ ε. Không cắt y về miền trạng thái.
2. Tính G(x) = min(2x, 1/4+x/2). Cổng 0 giữ thứ tự (G(a),G(b)); cổng 1
   đảo thành (G(b),G(a)). Gọi cặp này là v. Lớp §6 còn trộn v.
3. Mọi s′ ∈ [0,C]² với |s′[i]−v[i]| ≤ ρ ở từng tọa độ đều có thể xảy ra,
   kể cả sau lần đọc cuối. ε,ρ không âm. Chính sách chỉ phân nhánh theo y.

Xem `Robust`: lượng từ phổ quát trên cả y và s′, nhưng chọn nhánh con trước
khi biết s′. Luôn có phản hồi chính xác và bước danh định hợp lệ. Sai số
được phép phối hợp bất lợi theo thời gian; không dùng giả thiết xác suất.
G tăng nghiêm ngặt, có nghịch đảo y/2 khi y ≤ 1/3 và 2y−1/2 khi y > 1/3.
Do đó mỗi chuyển danh định là song ánh toàn hình vuông (`plane_bijective`).
Ở lớp này tương tác chỉ qua hoán đổi; không gọi đó là trộn đồng thời.

## 2. Hai thời điểm rõ, không cần liên tiếp

[RecognitionPlaneBudget.lean](../../Nullivance/Nullivance/RecognitionPlaneBudget.lean).
Theo dõi một tọa độ gốc qua thứ tự cổng hiện tại. Đặt

    L₀ = 0, H₀ = δ
    Lₙ₊₁ = min(C, G(Lₙ)+ρ)
    Hₙ₊₁ = max(Lₙ₊₁, G(Hₙ)−ρ)
    Clear(n) ⇔ Lₙ + 2ε < Hₙ.

L là quỹ đạo cao nhất từ mức 0. Trước khi hai miền gặp nhau, H là quỹ đạo
thấp nhất từ mức dương. Nếu hai miền gặp, công thức cho đối thủ chọn cùng
điểm L rồi đi cùng nhau. **Sau khi gặp, H không còn là cận dưới của mọi
đường dương.** Việc chọn L khi đó hợp lệ nhờ G không giảm và L ≤ H
(`ordered`, `low_path`, `high_path`, `stuck`). Khi Clear, mọi đường từ
0 cho y ≤ L+ε; mọi đường dương cho y > L+ε. `Tracks` chỉ đòi cận dưới
khi L < H, đúng với quy nạp `tracks_step` và phép đọc `read_ok`.

**Định lý** (`exact_budget`). Có cây thích nghi thắng trong k lần đọc
khi và chỉ khi tồn tại 0 ≤ i < j < k với Clear(i) và Clear(j). Số lượt
tối thiểu bằng chỉ số rõ **thứ hai** cộng 1. Khi bằng ngưỡng, hai khoảng
đóng có điểm chung nên không được tính.

**Đủ.** Chờ đến i bằng cách đọc cổng 0 và bỏ phản hồi. Đọc cổng 1 để
phân loại b gốc. Nếu b = 0 thì dừng và trả sai. Nếu b dương, sau lần đảo
cổng ấy tọa độ xuất phát từ a nay ở cổng 1. Chờ bằng cổng 0 đến j rồi
đọc cổng 1, trả đúng khi y ≤ Lⱼ+ε. Quy nạp theo ngân sách còn lại cho
`finish_ok`, `strategy_ok`. Các lượt chờ vẫn làm thay đổi trạng thái.
Phân nhánh giúp dừng sớm; định lý không nói lịch cố định là bất khả thi.

**Cần.** Trước thời điểm rõ đầu tiên, cho từng mức gốc đi theo L,H với
đúng hoán đổi cổng. Đối thủ trả cùng L+ε cho cả hai mức ở cổng được chọn
(`legal`, `obscure`). Ba mẫu đầu §1 vì thế có thể còn cùng một lịch sử.
Tại một thời điểm rõ, bất kể cổng nào, mẫu đúng có một mẫu sai trùng
tọa độ đang đọc: một trong hai mẫu hằng (0,0), (δ,δ). Giữ riêng cặp đó
bằng phản hồi chung. Nếu không có thời điểm rõ tiếp theo trước khi hết
lượt thì hai nhãn khác nhau buộc về cùng một lá. Quy nạp trên **mọi** cây
kể cả dừng sớm (`pair`, `trio`, `necessary`). Không cần giả định cây chờ
hoặc hỏi theo lịch của chứng minh chiều đủ.

## 3. Giới hạn thời gian có ích

[RecognitionPlaneDecision.lean](../../Nullivance/Nullivance/RecognitionPlaneDecision.lean).

- Nếu ρ > 0, G(x) ≥ x nên Lₙ ≥ min(C,nρ). Với mọi N tự nhiên sao cho
  Nρ ≥ C, sau N không còn chỉ số rõ nào, kể cả n = N. `cutoff` cho
  (tồn tại k thắng) ⇔ (thắng với N). Đây là **cận trên** cho thời điểm cần
  kiểm, không phải số lần tối thiểu. Không phải mọi quỹ đạo thật đều
  nhập lại: chỉ cần đối thủ có quyền buộc thất bại.
- Nếu ρ = 0, có ngân sách hữu hạn thắng đúng khi 2ε < C (`clean_possible`).
  L luôn bằng 0, H không giảm. Nếu H chưa vượt 2ε, mỗi bước tăng ít nhất
  min(δ,(C−2ε)/2). Khi lượng này dương, tính Archimedes buộc có bước vượt;
  bước sau vẫn rõ. Chiều cần vì H ≤ C.

Ví dụ δ=ε=1/16, ρ=1/64. Số đo thật cách nhau tệ nhất như sau trước khi
hai miền gặp (đơn vị 1/128; ngưỡng 2ε là 16 đơn vị):

| Chỉ số n | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Hₙ−Lₙ | 8 | 12 | 20 | 29 | 21,5 | 6,75 | 0 |
| Rõ | không | không | có | có | có | không | không |

Lượt 3 và 4 đủ; đợi tới lượt 5 mới bắt đầu phân loại thì đã quá muộn
nếu không giữ được kết quả trước. Tăng ρ lên 1/32, bộ kiểm tra tại N=16
trả sai: theo cận trên, tăng thêm ngân sách cũng không có cách thắng.

## 4. Không đánh mất thông tin gốc: hai nghĩa

[RecognitionPlaneRetention.lean](../../Nullivance/Nullivance/RecognitionPlaneRetention.lean).
`Apart` xét mọi cặp quỹ đạo có **cùng lịch sử phản hồi**, cho phép hai
chuỗi sai số khác nhau. Yêu cầu hai trạng thái hiện tại khác nhau tại
mọi tiền tố kể cả sau bước chuyển cuối, chặt hơn quy ước dừng trước
đọc phá hủy ở DR-0200. Khi phản hồi đã khác, lịch sử đã tách được cặp.

1. **Giữ nhãn.** Mọi cây đúng về Q đều bảo đảm Apart cho hai nhãn gốc
   trái nhau (`label_intact`). Nếu nhập làm một tại cùng lịch sử, dùng
   phản hồi chính xác và chuyển danh định tiếp theo để bác bỏ cây con
   (`incompatible`). Đây không phải yêu cầu Q hiện tại bất biến.
2. **Giữ mẫu.** Đòi hỏi Apart cho mọi cặp mẫu gốc khác nhau, kể cả cùng
   nhãn. Không phải có thể dựng lại các số thực từ riêng lịch sử đo.

**Định lý** (`strong_iff`). Cây vừa đúng Q vừa giữ mẫu tồn tại đúng khi
có hai chỉ số rõ trong ngân sách và (ρ = 0 hoặc δ = C).

- Với ρ = 0, mỗi bước là đơn ánh theo §1 nên mọi cây giữ mẫu.
- Nếu ρ > 0 và δ < C, chọn hai mẫu trùng 0 ở cổng được hỏi đầu tiên, cổng
  còn lại lần lượt là max(δ,C−ρ) và C. Đều hợp lệ, khác nhau, cùng trả 0.
  Do x ≤ G(x) ≤ C, điểm danh định của mẫu thứ hai là bước chuyển được phép
  của cả hai. Một lượt đã có thể nhập mẫu (`collision`). Không thể dừng
  không đọc vì miền có hai nhãn. Đây là mất **bảo đảm** giữ mẫu, không phải
  mọi lần chạy đều mất.
- Khi δ = C, chỉ có bốn mẫu. Nếu có hai thời điểm rõ thì ngay n=0 và n=1
  đều rõ: sau bước đầu, nếu còn tách được thì H ≤ C−ρ và L ≥ ρ; bước đầu
  đạt các biên này khi còn rõ (`early`). Hai lượt đọc liên tiếp đủ. Mẫu
  trùng phản hồi đầu có cùng bit b; nếu còn khác bit a, hai khả năng ở
  cổng tiếp theo rời nhau dù có nhiễu. Do đó trạng thái khác ngay cả nếu
  dừng sớm và không thể tiếp tục với phản hồi chung (`two_reads`).
  Đây là ngoại lệ rời rạc, không đại diện cho miền liên tục.

## 5. Kiểm tra bằng số hữu tỉ

`scan` cập nhật L,H và bit đã thấy lượt rõ nào chưa, dừng khi thấy lượt
rõ thứ hai hoặc hết k. `scan_spec` quy nạp theo số bước còn lại, phân
biệt lượt đã có trước với lượt trong phần đang xét. `check_spec` liên kết
cặp kết quả (thắng Q, thắng Q và giữ mọi mẫu) với định lý §2 và §4. Ví dụ:

```lean
#eval Plane.check (1/16) (1/16) (1/64) 3 -- (false,false)
#eval Plane.check (1/16) (1/16) (1/64) 4 -- (true,false)
#eval Plane.check (1/16) (1/16) (1/32) 16 -- (false,false)
#eval Plane.check (1/2) (1/8) (1/16) 2 -- (true,true)
```

Phải cho δ,ε,ρ hữu tỉ khớp Config hợp lệ. Không tự phát hiện tham số sai
hay dữ liệu nhập giả. Mỗi lượt quét kiểm một bất đẳng thức rõ, tối đa k
lượt và hai lần tính G mỗi lượt theo mã. Đây không phải định lý về chi phí
bit hay thời gian thật. Cận dưới số lượt đo là định lý về chính sách.

## 6. Trộn đồng thời hai chiều

[RecognitionPlaneMix.lean](../../Nullivance/Nullivance/RecognitionPlaneMix.lean).
Với 0 < w < 1/2, sau phép chuyển danh định v ở §1, thay v bằng

    z₀ = (1−w)v₀ + w v₁,     z₁ = w v₀ + (1−w)v₁,

rồi mới cho sai số quá trình bán kính ρ trên mỗi tọa độ. Cả hai đầu ra
phụ thuộc cả hai đầu vào. Vì G tăng nghiêm và các hệ số dương, thay đổi
mỗi tọa độ riêng làm thay đổi cả hai đầu ra danh định.

**Hai bậc tự do.** Định thức phép trộn là 1−2w > 0. Từ z khôi phục vᵢ bằng
((1−w)zᵢ−wz₁₋ᵢ)/(1−2w). `blend_inverse`, `mixed_inj` chứng minh đơn ánh;
`square` còn chứng minh ảnh của **toàn hình vuông trạng thái** chứa
[w/2,(1−w)/2]²: công thức ngược cho giá trị trong [0,C] trên hình vuông
nhỏ này, rồi dùng song ánh §1. Không giả định mọi điểm của hình vuông nhỏ
đều đạt được từ một miền tiên nghiệm hẹp. Tại w=1/2 hai đầu ra trùng
nhau, nên bỏ giả thiết này sẽ làm hỏng khẳng định đơn ánh.

**Chuyển bảo đảm từ lớp cơ sở.** Mỗi tọa độ lệch tối đa w/2 vì
|zᵢ−vᵢ| = w|v₁₋ᵢ−vᵢ| ≤ wC. Theo bất đẳng thức tam giác:

    Next(ρ−w/2) ⊆ MixedNext(ρ,w) ⊆ Next(ρ+w/2).

Bao hàm bên trái chỉ áp dụng khi ρ ≥ w/2. Tín hiệu đọc và miền gốc không
thay đổi. Quy nạp trên cùng cây với mỗi phản hồi và mọi bước tiếp theo:
thắng ở bài toán ngoài (ρ+w/2) là **đủ**; thắng ở bài toán trong (ρ−w/2)
là **cần**. Tương tự cho giữ mẫu, vì lượng từ trên cả hai quỹ đạo cũng
thu hẹp theo bao hàm. Xem `sufficient`, `required`, `strong_sufficient`,
`strong_required`. `mixed_label` bảo toàn phân biệt nhãn khi cây đúng.
Nếu bài toán ngoài thua và bài toán trong thắng, chưa quyết định được.
Không thay bán kính âm bằng 0: chuyển danh định của lớp cơ sở có thể
không thuộc tập bước của thiết bị trộn.

**Trường hợp khớp cận** (`demo_exact`, `demo_not_full`). Với
δ=1/16, ε=1/16, ρ=1/64, w=1/128, bán kính trong và ngoài là 3/256 và
5/256. Ba lượt không đủ ngay cả ở bài toán trong; bốn lượt đủ ngay cả ở
bài toán ngoài. Tính bằng `check_spec` và số hữu tỉ trong Lean. Thêm
ngân sách không làm mất hai chỉ số rõ, bớt ngân sách không thể tạo thêm.

| Lượt | Cổng | Phản hồi và hành động |
|---|---|---|
| 1–2 | 0 | Bỏ qua phản hồi, vẫn chuyển trạng thái. |
| 3 | 1 | Nếu y ≤ 31/256, trả Q sai. Nếu lớn hơn, tiếp tục. |
| 4 | 1 | Nếu y ≤ 51/256, trả Q đúng; ngược lại trả sai. |

Ngưỡng từ L₂+ε = (15+16)/256 và L₃+ε = (35+16)/256 của bài toán ngoài.
Không diễn giải phản hồi cuối như phép đo chính xác a gốc. Vì 3/256 > 0
và δ < C, ngay bài toán trong đã loại mọi cây giữ đầy đủ. Vậy **không**
thể vừa thắng vừa giữ mọi khác biệt gốc, dù Q nhận biết được.

### Giới hạn và phản biện

Quy tắc trộn đối xứng cố định, độ lợi giống nhau, cận sai số chữ nhật,
cả hai cổng truy cập được và khoảng cách đầu vào δ đã biết. Không có
hiệu chỉnh theo dữ liệu thực. Lõi FOUR không phải giả thiết cần cho
định lý điều khiển sau khi quy Q về hai bit. Không nhận tính mới của
nguyên lý quan sát, điều khiển chủ động hay cận sai số. Nghĩa vụ tiếp:
đặc trưng chính xác các miền tương thích tương quan sau trộn khi hai
cận không khớp, thay vì chỉ bọc sai số bằng hình chữ nhật.

## 7. Tái lập và kiểm tra đối nghịch

Cây F tại `5d5b735b8ad399bb55355f356af332278e081cbf` cộng các mốc cục bộ
DR-0198–0201. Riêng commit nền không đủ. Từ cây đúng hash hoặc giải nén
`output/DR-0201/DR-0201-reproduction.zip` vào thư mục mới, chạy ở gốc:

```powershell
python -B scripts/Test-LeanResearchGate.py
python -B scripts/Test-PlaneRecognition.py
python -B scripts/Verify-LeanResearch.py --jobs 5
```

Cổng cuối bao gồm các lệnh có thể chạy riêng từ Nullivance:

```powershell
lake build
lake env lean ResearchValidation.lean
lake env lean RecognitionValidation.lean
lake env lean PlaneRecognitionValidation.lean
```

[Đối chứng Python](../../scripts/Test-PlaneRecognition.py), SHA-256
`c86e32eb1fb5b79c14642c12425d89fa928c11530be67518bff344532b3a5f3e`,
mã 0. Một phía dùng tập mẫu bốn góc {0,δ}² và đối thủ chuyển trạng thái
cố định đưa hai mức xích lại gần nhau. Xét cây với hai cổng, phản hồi
tại đầu mút khoảng đóng (mọi tập khả thi còn lại nằm trong một tập như
vậy; đầu mút cũng được thử). Phía kia đẩy các khoảng đầy đủ bằng tính đơn
điệu, dùng hai lần đọc rõ. Hai cách khớp 2.646/2.646 trường hợp ngân sách
(294 bộ tham số × k từ 0 đến 8). Kiểm thêm va chạm ở cổng chưa đọc hoặc
thử giữ mẫu ở miền nhị phân hay bước xác định. Kiểm riêng §6 bằng số hữu
tỉ trên cả bốn hình chữ nhật gốc, kể cả hình suy biến: đẩy các góc dưới
và trên theo luật trộn thực, xác nhận hai ngưỡng, loại ba lượt qua bài
toán trong. Đây là kiểm tra chéo, không thay chứng minh lượng từ thực.

### Biên bản cuối cùng

Lean 4.32.1; 11 kiểm thử cổng mã 0. Build 3.229 tác vụ, 230 mô-đun
được bao phủ, 64/64 tệp kiểm toán, 66/66 lệnh mã 0. 301 đầu vào được
đối chiếu lại cuối lượt. LibraryTrustValidation kiểm 10.181 khai báo,
93 cạnh phụ thuộc native cũ khớp baseline. Không thay ngoại lệ.
[Audit](../../Nullivance/PlaneRecognitionValidation.lean) in kiểu và
phụ thuộc của 60 định lý mới, chỉ dùng tập con của propext, Classical.choice,
Quot.sound; 10 ví dụ norm_num, 4 lệnh #eval. Không thêm tiên đề hay
lỗ chứng minh. Đây là cổng nghiên cứu, không phải chứng nhận xuất bản.

- `output/lean-research/20261221T021823Z-ff50456f/receipt.json`,
  SHA-256 `3a6fafd73aeb0d92cca0fb920681ecdfa8a8c8357882c3c30cf2009294647945`.
- `PlaneRecognitionValidation.lean.log` cùng thư mục, SHA-256
  `4b8638fda77fb0d28a9593a620d874c9773559330bffef655df115fce6e7ea89`.
- Gói tái lập có nguồn theo receipt, hồ sơ, log, script và bảng SHA-256.
  Không gồm lịch sử Git hoặc cache Mathlib; máy mới có thể cần tải phụ thuộc.
