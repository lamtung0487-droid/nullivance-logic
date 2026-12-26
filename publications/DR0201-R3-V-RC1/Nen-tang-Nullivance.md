# Nền tảng của Nullivance
## Từ hai kênh bằng chứng đến phép đo làm đổi trạng thái

Trinh Tung Lam · Chuyên khảo R3 · Bản chốt để phản biện · 26.12.2026

Một thiết bị trả số không. Đó có thể là số đo đúng. Nhưng từ số đo đúng này, ta có biết vì sao nó bằng không? Nếu thí nghiệm tiếp theo làm thay đổi mẫu, cần đo gì trước để vẫn trả lời được câu hỏi về mẫu gốc?

## Tóm tắt

Chúng tôi tách ba đối tượng: bằng chứng thuận và nghịch của một mệnh đề, cấu trúc sinh ra chúng, và lịch sử mà người đo thực sự có. Phép cắt ngưỡng đưa phần mệnh đề về bốn giá trị. Ngay cả khi khôi phục được hai kênh số thực, người đo vẫn có thể không biết cấu trúc ẩn.

Thuộc tính Q đòi cả hai cường độ bằng không và cả hai cấu trúc khác trung tính. Khi đo chính xác trên hai bản sao, ngoài hai cường độ, ta chỉ cần nhận ra cấu trúc trung tính ở từng phía. Trên một mẫu duy nhất, lần đo đầu có thể xóa chính sự khác biệt cần tìm.

Trong mô hình khuếch đại và đổi cổng, hai thời điểm đo đủ rõ là điều kiện cần và đủ. Với trộn đồng thời, chúng tôi có hai cận. Tại một bộ tham số, bốn lượt vừa đủ để biết Q nhưng không có ngân sách hữu hạn nào vừa biết Q vừa giữ mọi khác biệt gốc.

> Biết câu trả lời, giữ khả năng phân biệt các mẫu và dựng lại mẫu ban đầu là ba yêu cầu khác nhau.

## Hướng dẫn đọc

~02–09   Logic mệnh đề, bốn dấu và hệ chứng minh
~10–22   Quan sát, can thiệp trên bản sao và sai số
~23–29   Hồ sơ dữ liệu, lượng từ và đối chiếu lý thuyết
~30–38   Động lực một mẫu, giới hạn và kết luận
~39–47   Bản đồ, chỉ mục Lean và nguồn học thuật

---

# 01   Vì sao bắt đầu từ số không?

Hãy đặt hai căn phòng sau một bức tường. Trong phòng A không có ai gửi thông điệp. Trong phòng B, một thông điệp đã được soạn nhưng chưa phát. Một máy thu chỉ báo cường độ bằng 0 trong cả hai trường hợp. Gán cùng số 0 cho hai lần đo là hoàn toàn đúng. Suy từ số đo ấy rằng hai căn phòng giống nhau lại là một bước khác, cần chứng minh.

Ở đây căn phòng chỉ là một ví dụ để đặt câu hỏi. Ta chưa có căn cứ cho rằng một thiết bị thật có phép đo mô tả dưới đây. Ta cần một ngôn ngữ trong đó có thể lần lượt chỉ ra hai trạng thái, xác định quan sát nào làm chúng trùng nhau và chứng minh hệ quả của sự trùng nhau ấy.

## Từ trực giác đến ba câu hỏi kiểm chứng được

Chúng tôi gọi α là cường độ và Θ là cấu trúc. Một cường độ bằng không không nhất thiết xác định cấu trúc đi kèm. Thay vì xem trực giác ấy như một tiên đề về tự nhiên, ta xét ba câu hỏi có thể kiểm tra trên một mô hình xác định.

| Trực giác ban đầu | Câu hỏi toán học có thể kiểm tra |
| Nghĩa và khác biệt | Hai trạng thái nào bị phép quan sát đồng nhất? Thuộc tính cần biết có đổi giữa chúng không? |
| Chân lý và biểu hiện | Nếu rút hai độ lớn về hai bit trước khi tính, ta có thu cùng kết quả như tính trước rồi chiếu không? |
| Cấu trúc khi α = 0 | Có hai trạng thái cùng biểu hiện mà chỉ một trạng thái thỏa điều kiện cấu trúc đã định nghĩa không? |

## Một giới hạn ngay từ điểm xuất phát

Cho phép Θ tồn tại trong kiểu dữ liệu khi α = 0 là lựa chọn mô hình. Từ đó không suy ra ngoài tự nhiên có một thực thể ẩn, càng không suy ra nó gây tác động. Muốn nói tới tác động, ta phải nêu phép biến đổi và chứng minh ảnh quan sát của hai trạng thái sau biến đổi khác nhau.

:Cách đọc: [số] dẫn tài liệu ở tr. 44–45 và 47. L và M dẫn tới tên định lý Lean ở tr. 41–43 và 46. Nhấn vào mã để mở trang tương ứng. Phụ lục B hướng dẫn kiểm tra.

---

# 02   Từ nguồn bằng chứng đến kết luận

Phép ⊕ giữ lại phần bằng chứng chung. Một câu hỏi khác là liệu các quy tắc suy diễn có cho đúng những kết luận bắt buộc trong mọi định giá hay không. Phép chiếu theo ngưỡng là cầu nối giữa hai câu hỏi: nó biến cách tính trên số thực thành cách kiểm tra trên hai bit.

@chain
## Ba loại đối tượng

**Trạng thái sinh s.** Một giả thuyết về nguồn tạo bằng chứng. Với mỗi nguyên tử có hai phía, mỗi phía gồm một cường độ và một cấu trúc. Mũi tên đầu tiên phải được chỉ định, không thể suy ra chỉ từ bảng chân trị.

**Định giá v.** Với mỗi nguyên tử p, đặt v(p) = (t,f). Mọi công thức mệnh đề được tính hoàn toàn từ các cặp ấy. Hai mô hình sinh cho cùng định giá không thể làm công thức trong lõi đổi giá trị. Lõi cũng hoạt động khi cấp thẳng v, không dùng tầng sinh.

**Câu trả lời tại ngưỡng.** Với τ đã chọn, hỏi mỗi phía có đạt τ không. Hai câu trả lời nhị phân tạo thành một giá trị trong FOUR. Ta có thể hỏi tiếp một dấu cụ thể, nhưng từ một dấu đơn lẻ không nên suy ra cả cặp.

## Vì sao cần một chứng minh trên miền thực?

Kiểm tra trên một lưới không tự quyết định điều xảy ra ngay tại ngưỡng hoặc giữa hai điểm lưới. Các chứng minh sau dùng đồng nhất thức và quy nạp. Trong định nghĩa thuộc tính ẩn, α = 0 là đẳng thức chính xác. Một bản đo gần không chỉ cho phép thu hẹp miền khả thi.

:Mũi tên trong hình chỉ chiều tính toán. Muốn đảo chiều, phải nêu dữ liệu còn giữ được và thuộc tính muốn khôi phục. Xem §§09–13.

---

# 03   Hai kênh, bốn dấu, bốn giá trị

Cho tập nguyên tử đếm được p₀, p₁, … và một định giá v gán mỗi nguyên tử một cặp số thực trong [0,1]². Tọa độ t đo mức ủng hộ, f đo mức phản đối. “Độc lập” ở đây nghĩa là không buộc f = 1 − t hay áp đặt quan hệ nào khác lên cả hình vuông. Không có giả thiết độc lập xác suất.

> T⁺ : t ≥ τ       T⁻ : t < τ       F⁺ : f ≥ τ       F⁻ : f < τ

Các dấu là câu hỏi ở siêu ngôn ngữ. Chúng không phải bốn phép nối trong công thức. Ta dùng 0 < τ ≤ 1 và nhận trường hợp bằng ngưỡng về phía đạt. Đặt hτ(x) = 1 nếu x ≥ τ và bằng 0 nếu ngược lại. Phép chiếu πτ(t,f) cho cặp (hτ(t), hτ(f)).

@quadrants
## Tại sao không buộc hai phía bù nhau?

Nếu f = 1 − t thì B đòi 2τ ≤ 1, còn N đòi 1 < 2τ. Bởi vậy cùng một ngưỡng không thể cho phép cả hai loại giá trị trên đường bù. Cần nói đúng mức: tại τ = 0,5, điểm (0,5; 0,5) vẫn là B. Không đúng khi nói cứ buộc tổng bằng 1 thì cả hai loại đều biến mất ở mọi ngưỡng.

Trong hệ hai kênh, (0,8; 0,7) và (0,2; 0,3) lần lượt cho B và N ở ngưỡng 0,5. Một cờ “ủng hộ đã đạt” sẽ gom T với B, gom F với N. Việc ấy chỉ an toàn khi câu hỏi về phản đối không còn cần thiết.

:Đối chiếu L01–L03, L60. L60 kiểm tra chướng ngại của mô hình bù nhau bằng bất đẳng thức; không phủ định mọi phương pháp mã hóa bằng một số.

---

# 04   Nói “và” theo hai nghĩa

Công thức là cây hữu hạn sinh từ nguyên tử bằng ¬, ∧, ∨ và ⊕. Không có hằng chân trị trong ngôn ngữ này. Kéo theo vật chất p ⇒ q chỉ viết tắt cho ¬p ∨ q. Với x = (t,f), y = (u,w), áp dụng các quy tắc sau ở từng nút.

| Phép nối | Mức thuận | Mức nghịch | Cách đọc |
| ¬x | f | t | Đổi vai hai nguồn |
| x ∧ y | min(t,u) | max(f,w) | Một phản đối mạnh là đủ |
| x ∨ y | max(t,u) | min(f,w) | Cần phản đối cả hai |
| x ⊕ y | min(t,u) | min(f,w) | Giữ phần chung mỗi phía |

## Hai thứ tự giải thích hai phép lấy phần chung

Nếu x đứng dưới y theo thứ tự chân lý thì t ≤ u và f ≥ w. Tăng mức thuận hoặc giảm mức nghịch sẽ đi lên. Cận dưới lớn nhất theo thứ tự này là ∧. Nếu x đứng dưới y theo thứ tự thông tin thì t ≤ u và f ≤ w. Cận dưới lớn nhất lúc này là ⊕. Tăng thông tin có thể tăng cả hai phía, kể cả phản đối.

Ví dụ x = (0,8; 0,7), y = (0,2; 0,3). Cả x ∧ y và x ⊕ y đều có mức thuận 0,2. Mức nghịch lại lần lượt là 0,7 và 0,3. Đặt hai biểu thức dưới phủ định và hỏi T⁺ ở 0,5 sẽ phân biệt chúng. Vì thế chỉ xét mức thuận ở nút ngoài cùng chưa đủ để thay thế một phép nối trong mọi ngữ cảnh.

## Một phép nối có thật sự cần không?

Trên hai đầu vào T và F, mọi biểu thức chỉ dùng ¬, ∧, ∨ vẫn nhận giá trị T hoặc F. Nhưng T ⊕ F = N. Không thể định nghĩa đồng thuận bằng ba phép còn lại với yêu cầu bằng nhau trên cả hai tọa độ. Đây là kết quả về sức biểu đạt của ngôn ngữ đã chọn, không phải phát minh ra phép giao thông tin. Nếu chỉ hỏi phía thuận, xem §07a.

:Đối chiếu L01, L11, L14–L17. Chú ý: ⊕ của Nullivance là phép thường viết ⊗ trong tài liệu về song dàn [2, 3].

---

# 05   Tính trước hay chiếu trước?

Mức 0,51 và 0,99 rất khác nhau, nhưng cả hai cùng đạt ngưỡng 0,5. Nếu thay từng mức bằng một bit trước khi tính một công thức dài, liệu những khác biệt vừa bỏ có làm thay đổi câu trả lời cuối không?

## Định lý 1 · Phép chiếu chính xác

Với mọi công thức mệnh đề φ, định giá v và ngưỡng τ, kết quả tính trên số thực rồi chiếu trùng với tính trong FOUR sau khi chiếu từng nguyên tử. Viết E và E₄ cho hai cách đánh giá:

> πτ(E(v,φ)) = E₄(πτ ∘ v, φ).

**Chứng minh.** Trường hợp nguyên tử là định nghĩa. Với phủ định, đổi hai tọa độ trước hoặc sau phép thử cho cùng cặp. Số nhỏ hơn trong hai số đạt ngưỡng khi và chỉ khi cả hai đạt. Số lớn hơn đạt khi và chỉ khi có ít nhất một số đạt. Do đó hτ bảo toàn min và max. Áp dụng hai đồng nhất thức này cho từng tọa độ trong ba phép nối nhị phân, rồi quy nạp theo cây công thức. Đẳng thức của cặp bit kéo theo sự tương đương cho từng dấu.

## Tại sao hệ quả không phụ thuộc ngưỡng?

Với Γ hữu hạn, hệ quả có dấu Γ ⊨ sφ nói rằng mọi định giá thỏa tất cả dấu trong Γ đều thỏa sφ, với mọi ngưỡng được phép. Khi cố định một τ hợp lệ, định lý trên chuyển mọi phản mô hình liên tục thành phản mô hình FOUR. Chiều ngược lại, đọc mỗi bit như số thực 0 hoặc 1. Với 0 < τ ≤ 1, phép chiếu trả lại đúng hai bit ấy. Vì vậy quan hệ hệ quả trên mọi định giá tại mỗi ngưỡng hợp lệ là cùng một quan hệ.

Điều này không có nghĩa câu trả lời của một định giá cụ thể bất biến. Mức 0,6 đạt 0,5 nhưng không đạt 0,7. Ở τ = 0, đẳng thức chiếu vẫn đúng nhưng mọi điểm trong hình vuông cho B, nên bước dựng lại bốn giá trị không còn đúng.

:Lean L02–L03, L05–L07. Đẳng thức là kết quả cho ngôn ngữ ở §04. Không suy rộng tự động sang phép cộng, trung bình hay lượng từ vô hạn.

---

# 06   Mâu thuẫn nào làm đóng nhánh?

Đặt p là “cửa mở”, q là “đèn sáng”. Cho p nhận B và q nhận N. Khi đó T⁺p và T⁺¬p cùng đúng nhưng T⁺q sai. Một bất đồng ở cửa không đủ để kết luận về đèn. Đây là phản mô hình của nguyên tắc bùng nổ, không phải thủ tục chọn xem bên nào đáng tin.

## Một chứng minh có thể làm bằng tay

Từ T⁺(p ∨ q) và T⁻p, chứng minh T⁺q. Thêm dấu đối của kết luận, tức T⁻q. Do mức thuận của tuyển là max, muốn thỏa cả nhánh phải có T⁺p hoặc T⁺q.

@tree
Thay T⁻p bằng F⁺p thì nhánh trái không đóng. Phản mô hình B,N ở đầu trang thỏa cả T⁺(p ∨ q), F⁺p và T⁻q. Vậy thiếu ủng hộ không thể tùy tiện thay bằng có phản đối. Cũng trong phản mô hình đó, p và p ⇒ q đều đạt thuận, còn q thì không.

## Phạm vi của tính đầy đủ

Với nhánh hữu hạn, mỗi quy tắc phân rã giữ được một nhánh thỏa nếu đầu vào thỏa. Chiều ngược dùng một nhánh đã phân rã hết mà không có cặp dấu đối: gán độc lập hai bit của từng nguyên tử theo yêu cầu còn lại. Đó là ý tưởng của chứng minh đúng đắn và đầy đủ. Có thể quyết định bằng cách thử tối đa 4^n định giá cho n nguyên tử. Đây không phải cận tối ưu cho mọi thuật toán.

Dãy tiền đề vô hạn thuộc một câu hỏi khác. Tính compact mệnh đề cho phép rút một tập con hữu hạn đủ để suy ra kết luận hợp lệ. Nó không chỉ cách đọc một tập vô hạn cho bằng mô tả bất kỳ.

:L05–L09. Hình là cây minh họa do tác giả dựng. Việc hai quan hệ đóng nhánh quy nạp tương đương không tự sinh một tệp chứng minh kiểm tra được ở bên ngoài.

---

# 07   Khi hai phía bằng nhau

Bản thảo gốc đặt câu hỏi liệu mâu thuẫn có thể dẫn về trạng thái chưa biểu hiện hay không. Cần phân biệt phép ghép hai mức bằng chứng với việc quan sát trạng thái sinh. Một phép toán trong ngôn ngữ không mặc nhiên thay đổi trạng thái của thế giới.

## Mệnh đề 2 · Đồng thuận với phủ định

Nếu E(v,φ) = (t,f) và m = min(t,f), thì:

> E(v, φ ⊕ ¬φ) = (m,m).    Nếu m < τ ta có N; nếu m ≥ τ ta có B.

Chứng minh chỉ cần ghép (t,f) với (f,t) và lấy min ở mỗi phía. Tại τ = 0,5, hai ví dụ sau bác bỏ cách hiểu rằng mọi mâu thuẫn đều biến mất.

| Giá trị của φ | Giá trị của ¬φ | Sau đồng thuận | Chiếu |
| (0,9; 0,2) | (0,2; 0,9) | (0,2; 0,2) | N |
| (0,9; 0,7) | (0,7; 0,9) | (0,7; 0,7) | B |

Nếu φ và ¬φ cùng đạt thuận thì chính điều đó buộc m ≥ τ. Trong trường hợp này đồng thuận không thể cho N tại cùng ngưỡng. N ở dòng đầu cũng không chứng minh cường độ ẩn bằng 0. Bằng nhau, dưới ngưỡng và bằng 0 là ba tính chất khác nhau.

## Vì sao cần xem lại suy diễn tự nhiên?

Biểu thức ¬(p ⊕ q) và ¬p ⊕ ¬q trùng giá trị. Tuy nhiên các quy tắc ND ban đầu chỉ kiểm soát đủ phía thuận của ⊕. Có thể diễn giải ⊕ bằng ∧ mà vẫn giữ các quy tắc cũ, nhưng phép biến đổi vừa nêu sẽ thất bại: lấy p = T, q = F. Vì thế hệ ND cũ không suy được một hệ quả hợp lệ. Hệ tăng cường NDO có kết quả đầy đủ riêng cho hệ quả thuận. Bảng phân tích có dấu là hệ khác với cả hai.

:L04, L12–L13. Đẳng thức (m,m) là kết quả đại số. Nó không chứng minh có cấu trúc ẩn sau một phép đồng thuận.

---

# 07a   Loại bỏ một phép nối nghĩa là gì?

Hai bài toán nhìn giống nhau nhưng có tiêu chuẩn thành công khác nhau. Bài toán thứ nhất yêu cầu một công thức thay thế có cùng cặp giá trị ở mọi đầu vào. Bài toán thứ hai chỉ yêu cầu chứng minh được công thức gốc từ công thức thay thế và ngược lại trong hệ NDO dành cho phía thuận.

| Yêu cầu | Kết luận cho ⊕ |
| Bảo toàn cặp FOUR | Không thể loại bỏ. Đầu vào T và F ở §04 là phản ví dụ. |
| Suy dẫn hai chiều trong NDO | Có thể loại bỏ. Với mỗi φ có công thức truthCore(φ) không chứa ⊕ và tương đương theo nghĩa này. |

## Một phép dịch theo ngữ cảnh

Gọi P(φ) là công thức dành cho phía thuận của φ và M(φ) là công thức dành cho phía thuận của ¬φ. Bắt đầu bằng P(p) = p, M(p) = ¬p. Khi gặp phủ định, đổi P và M. Khi đi qua một nút nhị phân, áp dụng phép nối trong bảng lên hai kết quả con cùng cột.

| Nút | Cột P | Cột M |
| Hội ∧ | ∧ | ∨ |
| Tuyển ∨ | ∨ | ∧ |
| Đồng thuận ⊕ | ∧ | ∧ |

Xét ¬(p ⊕ q). Đường dịch đúng cho ra ¬p ∧ ¬q. Nếu chỉ thay ⊕ bằng ∧ ngay dưới dấu phủ định, ta được ¬(p ∧ q). Với p = T, q = F, phía thuận của công thức dịch đúng bằng 0, còn cách thay trực tiếp cho 1.

**Chứng minh.** Quy nạp đồng thời theo cây. Phủ định kép xử lý việc đổi cột; các quy tắc De Morgan xử lý hai cột của hội và tuyển. Với ⊕ ở cột M phải dùng hai chiều De Morgan của NDO. Sau đó các quy tắc đưa vào và loại bỏ bảo đảm tương đương suy diễn phía thuận với hội. Kết quả không cho phép thay thế tùy ý dưới mọi phép nối.

:L11–L13, L61–L62. Xem thêm Metatheory.truthCoreNeg và NDO.to_truthCoreNeg trong [20]. Không suy rộng thành tương đương toàn cặp.

---

# 08   Mô hình sinh α và Θ

Có thể bắt đầu logic ở §03 mà không hề biết t và f từ đâu ra. Muốn nghiên cứu sự thiếu biểu hiện có cấu trúc, ta cần thêm một mô hình cho nguồn sinh. Chúng tôi dùng khung G có số chiều nguyên d ≥ 1. Mỗi phía là một cặp gồm cường độ α trong [0,1] và cấu trúc Θ trong [0,1]^d.

## Một giao diện thay được

Hàm ổn định Φ nhận cấu trúc và trả một số trong [0,1]. Khung yêu cầu Φ(1 − Θ) = Φ(Θ) và Φ(η) = 1, với η là vectơ toàn 1/2. Cường độ hiệu dụng của một phía là αΦ(Θ). Một trạng thái có hai phía, cho ảnh quan sát ban đầu:

> init(s) = ( α₊ Φ(Θ₊),  α₋ Φ(Θ₋) ).

Đây là giả thiết của một cấu trúc toán học, không phải tiên đề mới áp cho mọi vật thể. Ở một chiều, lựa chọn chuẩn là Φ(θ) = 1 − 2|θ − 1/2|. Ở d chiều, trong khung chuẩn, lấy trung bình nhân của d giá trị thành phần. Chỉ một tọa độ ở cực 0 hoặc 1 cũng đủ làm tích chuẩn bằng 0. Kết luận về cực này không áp cho mọi khung cho phép.

## Tầng sinh có thu hẹp logic không?

Với mỗi cặp (t,f) trong hình vuông, chọn cả hai cấu trúc trung tính, hai cường độ lần lượt là t và f. Khi đó init trả đúng (t,f). Vậy init phủ lên cả hình vuông cho mọi khung hợp lệ. Không có định giá nào ở cấp nguyên tử bị loại chỉ vì ta gắn tầng sinh độc lập như trên.

Nhưng phủ lên không đồng nghĩa một-một. Ngay cả khi α dương, Θ và 1 − Θ có thể cho cùng ảnh. Kết quả dựa trên đối xứng cụ thể của Φ, không phải một giả thuyết về nguồn gốc của nghĩa.

:L20–L23, L79. Khung chuẩn cho một ví dụ tồn tại. Các giả thiết về khung không dùng để chứng minh tính đầy đủ mệnh đề.

---

# 09   Một định nghĩa về nhận biết

Gọi S là tập trạng thái, O là tập quan sát, o : S → O là cách đo và P là thuộc tính của trạng thái. Thuộc tính P nhận biết được qua o nếu tồn tại một quy tắc D trên quan sát sao cho D(o(s)) đúng khi và chỉ khi P(s) đúng, với mọi s.

## Định lý 3 · Điều kiện bất khả phân biệt

> P nhận biết được qua o  ⇔  với mọi s,t, nếu o(s) = o(t) thì P(s) ↔ P(t).

**Chứng minh.** Nếu D tồn tại, hai đối số bằng nhau cho cùng câu trả lời. Ngược lại, đặt D(y) đúng khi có ít nhất một trạng thái mang thuộc tính P và sinh ra y. Với y = o(s), nếu P(s) đúng thì chính s là nhân chứng. Nếu D(y) đúng, mọi nhân chứng của nó có cùng quan sát với s nên cũng cho cùng giá trị của P. Hai chiều đã đủ.

Quy tắc D trên là một mệnh đề tồn tại. Nó có thể đòi tìm trong một miền vô hạn không có cách duyệt. Không được đổi “tồn tại D” thành “có chương trình luôn trả kết quả sau hữu hạn bước”.

## Từ nhận biết toàn cục đến chứng nhận cục bộ

Với y cho trước, gọi C(y) là tập các s cho ra y. Nếu P thay đổi trên một tập C(y), không có quy tắc đúng cho mọi y. Nhưng một tập C(z) khác vẫn có thể buộc P. Đối với một dữ liệu cụ thể, cần cả hai điều kiện:

> Có ít nhất một trạng thái phù hợp; mọi trạng thái phù hợp đều thỏa P.

Điều kiện đầu tránh việc coi một hồ sơ vô nghiệm là chứng cứ cho mọi thuộc tính. Khi bắt đầu từ một trạng thái thật s, tập những trạng thái cùng quan sát với s luôn chứa s. Với một tệp nhập từ ngoài, người kiểm tra phải xác nhận có nghiệm thay vì mặc nhiên giả sử điều ấy.

:L24–L26 chứng minh tiêu chuẩn chung. L31 áp dụng cho một lịch sử đo cụ thể (§14). Nhận biết ở đây là xác định một thuộc tính từ thông tin, không phải ý thức.

---

# 10   Biết hết công thức thì biết đến đâu?

Giả sử người quan sát được hỏi về mọi công thức mệnh đề hữu hạn và nhận cả cặp bit, ở mỗi ngưỡng r thuộc một tập D đã chọn. Họ không được đọc số thực gốc. Liệu vô hạn câu hỏi phức tạp có bù được khoảng trống giữa hai ngưỡng không?

## Định nghĩa · Hồ sơ câu trả lời

Với định giá v, đặt H_D(v)(r,φ) = πr(E(v,φ)). Đây là một hàm toán học trên cặp ngưỡng và công thức. Viết H_D(v) = H_D(w) khi mọi câu trả lời tương ứng bằng nhau. Hai bit đã xác định cả bốn dấu. Tập D có thể rỗng; trong cách dùng thông thường D nằm trong (0,1].

## Bổ đề 4 · Chỉ cần so các nguyên tử

Hai hồ sơ bằng nhau khi và chỉ khi đối với mọi r trong D và mọi nguyên tử p, các cặp πr(v(p)) và πr(w(p)) bằng nhau.

**Chứng minh.** Chiều cần lấy ngay công thức một nguyên tử. Chiều đủ dùng Định lý 1: tại mỗi r, hai định giá đã chiếu giống nhau, nên đánh giá cùng một công thức trên chúng cho cùng kết quả. Không cần chọn trước giới hạn độ sâu công thức.

@cuts
## Một khoảng trống không thể chữa bằng suy luận

Lấy D = {0,25; 0,50; 0,75}. Đổi mức thuận của một nguyên tử từ 0,55 thành 0,70, giữ nguyên mọi tọa độ khác. Ở cả ba ngưỡng, kết quả lần lượt là đạt, đạt, không đạt. Do bổ đề, không một công thức phức hợp nào phát hiện được thay đổi ấy. Thêm phép đo tại 0,60 thì chính nguyên tử đã đủ phân biệt.

:L52, dựa trên L02. Mọi công thức ở đây chỉ dùng bốn phép nối của §04. Thêm hằng so sánh số học hoặc phép nối mới có thể đổi kết luận.

---

# 11   Khi nào khôi phục được định giá?

## Định lý 5 · Áp dụng nguyên lý lát cắt [13,14]

Cho D là tập ngưỡng thực bất kỳ. Hai điều sau tương đương:

**(i)** Với mọi định giá v,w có các tọa độ trong [0,1], nếu H_D(v) = H_D(w) thì v = w.

**(ii)** Với mọi 0 ≤ x < y ≤ 1, tồn tại r thuộc D thỏa x < r ≤ y.

**Chiều đủ.** Giả sử v,w khác nhau. Có một nguyên tử và một phía mà hai giá trị khác nhau. Đổi thứ tự nếu cần để được x < y. Theo (ii), chọn ngưỡng r trong (x,y]. Tại r, x không đạt nhưng y đạt. Chính nguyên tử đó có hai câu trả lời khác nhau, trái với sự bằng nhau của hồ sơ.

**Chiều cần.** Giả sử có một khoảng (x,y] không chứa ngưỡng nào của D. Đặt v(p) = (x,x) và w(p) = (y,y) cho mọi p. Mỗi r thuộc D hoặc không lớn hơn x, hoặc lớn hơn y. Hai tọa độ của hai định giá vì thế luôn cho cùng bit tại r. Bổ đề 4 cho hai hồ sơ giống nhau, nhưng v khác w. Vậy (i) sai.

Đối với từng cặp, biên trái phải mở: ở r = x cả hai đều đạt. Biên phải được đóng: ở r = y chỉ y đạt. Nếu chỉ xét x,y trong một lưới hữu hạn, kết luận bất khả thi cho mọi danh sách hữu hạn dưới đây không còn áp dụng.

## Ba hệ quả

**Tất cả ngưỡng hợp lệ** đủ: chọn r = y. **Tất cả ngưỡng hữu tỉ hợp lệ** cũng đủ: giữa hai số thực phân biệt luôn có số hữu tỉ. Không cần một ngưỡng vô tỉ để tách một cặp cụ thể.

**Không tập hữu hạn nào đủ trên cả đoạn.** Nếu không có ngưỡng trong (0,1], ngay 0 và 1 cũng không tách được. Nếu có, gọi m là ngưỡng dương nhỏ nhất trong đoạn. Khoảng (0,m/2] bị bỏ trống.

:L53–L56 và L59. Xem đối chiếu với lát cắt mờ ở phụ lục G. Định lý chứng minh tính đơn ánh trên miền bị chặn. Nó không cung cấp thuật toán xuất một số thực chính xác sau hữu hạn truy vấn.

---

# 12   Vẫn không thấy được cấu trúc ẩn

Gọi s là một họ trạng thái sinh, mỗi nguyên tử n mang trạng thái s(n) trong cùng một khung G. Ảnh quan sát ban đầu vₛ(n) = init(s(n)) tạo hồ sơ thụ động H_D(vₛ). Gọi một phía là quasivant khi α = 0 nhưng Θ khác vectơ trung tính. Thuộc tính Q của trạng thái đòi cả hai phía đều quasivant.

## Định lý 6 · Ranh giới giữa hai lần mất thông tin

Với mọi khung hợp lệ, nếu D thỏa điều kiện tách ở §11 thì hai hồ sơ thụ động bằng nhau khi và chỉ khi từng nguyên tử có cùng ảnh init. Tuy vậy, với mọi D và mọi nguyên tử k, không có bộ giải mã từ hồ sơ thụ động nhận biết chính xác Q tại k cho mọi họ trạng thái.

**Chứng minh.** Vế thứ nhất dùng Định lý 5 trên hai ảnh bị chặn; chiều đảo là thay thế hai ảnh bằng nhau. Để chứng minh vế thứ hai, dùng cùng một trạng thái A ở mọi nguyên tử của họ thứ nhất và B ở mọi nguyên tử của họ thứ hai.

| Trên cả hai phía | α | Θ | Ảnh init | Q |
| Trạng thái A | 0 | Toàn 0 | (0,0) | Có |
| Trạng thái B | 0 | Toàn 1/2 | (0,0) | Không |

Điều kiện d ≥ 1 bảo đảm hai cấu trúc khác nhau. Do nhân với 0, ảnh của hai họ bằng nhau, bất kể Φ hợp lệ nào. Vì thế mọi ngưỡng và mọi công thức đều cho cùng câu trả lời. Áp dụng Định lý 3 tại nguyên tử k. Một quy tắc duy nhất không thể trả đúng cả hai giá trị của Q.

## Điều gì đã mất trước khi suy luận?

Một khoảng trống trong D có thể được lấp bằng phép thử mới. Hai trạng thái đã trùng nhau ở init thì ngay cả thay D bằng toàn bộ miền ngưỡng cũng không đủ. Muốn phát hiện khác biệt ấy, cần thay đổi cái có thể quan sát, không chỉ tăng số câu hỏi đặt lên cùng ảnh.

:L20, L24–L26, L57–L58. Phần bổ sung kết hợp các định lý có sẵn; không tuyên bố đây là nguyên lý mới của lý thuyết thông tin.

---

# 12a   Im lặng có bác bỏ được Q không?

Thất bại của một bộ giải mã chung không có nghĩa là không thể kết luận gì từ từng hồ sơ. Cố định khung G, một nguyên tử k và một hồ sơ do một họ trạng thái s thực sự sinh ra. Các nguyên tử được chọn trạng thái độc lập. Tập D tùy ý, kể cả rỗng.

## Định lý 6a · Phân loại thụ động tại từng hồ sơ

Gọi z là cặp (0,0). Ta nói k có **chữ ký im lặng** khi ở mọi r thuộc D, phép chiếu của init(s(k)) trùng với phép chiếu của z.

| Dữ liệu tại k | Biết Q? | Biết không Q? |
| Cùng chữ ký với z | Không | Không |
| Khác chữ ký với z | Không | Có |

**Chứng minh.** Q kéo theo init = z ở cả hai phía. Vì nguyên tử k cũng là một công thức, một câu trả lời khác chữ ký z loại bỏ tất cả trạng thái Q. Ngược lại, nếu chữ ký trùng, thay riêng trạng thái tại k lần lượt bằng A và B của §12, giữ nguyên mọi nguyên tử khác. Mỗi thay thế giữ nguyên mọi bit nguyên tử ở D. Theo Bổ đề 4, ngay cả các công thức chứa đồng thời k và các nguyên tử khác cũng không đổi. Hai khả năng trái Q vẫn cùng phù hợp.

## Hai cách hiểu sai về số không

Ở D = {0,5}, cặp (0,4; 0,1) cho hai bit 00. Chủ thể nhìn thấy hai bit đó không được phép kết luận Q sai, dù người biết cặp số gốc có thể kết luận như vậy. Thêm ngưỡng 0,4 thì phía thuận đạt ngay tại biên và Q bị bác bỏ.

Nếu D tách mọi cặp số thì có chữ ký im lặng đúng khi ảnh bằng z. Nếu D rỗng thì mọi ảnh đều có chữ ký im lặng. Đây là hai trường hợp của cùng tiêu chuẩn, không cần thay định nghĩa Q.

> Không có hồ sơ thụ động khả thi nào xác nhận Q trên miền này. Một số hồ sơ lại đủ để bác bỏ Q.

:L52, L57, L66–L67. Nếu có phương trình liên kết các nguyên tử, phép thay riêng tại k có thể không hợp lệ. Đối với hồ sơ nhập tùy ý phải kiểm tra khả thi trước.

---

# 12b   Tầng sinh có thực sự cần thiết?

Đây là phép thử đối với động cơ xây dựng mô hình. So sánh một hệ chỉ giữ (t,f) với một hệ giữ α và Θ. Cần chỉ rõ hệ đầu được phép giữ gì và hai hệ phải trả lời câu hỏi nào.

## Mệnh đề A · Thụ động: cùng tập định giá

Với một khung G bất kỳ và một họ trạng thái tự do trên các nguyên tử, tập tất cả ảnh init chính là tập tất cả định giá trong hình vuông đơn vị. Chiều thuận do α và Φ đều thuộc [0,1]. Chiều ngược đặt cấu trúc trung tính ở từng nguyên tử và lấy cường độ bằng hai số cần biểu diễn.

Không có công thức mệnh đề thụ động nào bắt buộc ta phải dùng mô hình sinh để giải thích tập định giá ấy. Kết luận không còn tự động đúng nếu có luật chung liên kết các nguyên tử hoặc trạng thái ở các thời điểm khác nhau.

## Mệnh đề B · Chủ động: khi nào hai số không đủ?

Xét giao thức hai phép đo ở §13a. Nếu giao thức này nhận biết Q, không có hàm xác định f nào từ cặp init tái tạo đúng toàn bộ phản hồi của giao thức cho mọi trạng thái. Thật vậy, ghép f với bộ giải mã Q sẽ cho một bộ giải mã từ init, mâu thuẫn với cặp trạng thái ở §12.

| Mô hình cho trước | Có thể tái tạo phản hồi không? |
| Chỉ giữ đúng init | Không, nếu giao thức phân biệt được Q. |
| Lưu thêm thông tin | Chưa bị loại trừ. Phải mô tả thông tin thêm. |
| Chọn hai số khác để mã hóa | Không thuộc phát biểu. Đây không phải cận dưới về số chiều. |

Phân biệt này cho một lý do có thể kiểm tra để giữ thông tin nguồn. Nó không chứng minh α/Θ là biểu diễn duy nhất, tối thiểu hay mô tả thật của một vật thể.

:L20–L26, L69, L79, L82. Cách đặt câu hỏi liên quan đến quan sát được và các trạng thái không thể phân biệt trong lý thuyết hệ thống [15].

---

# 13   Thay phép đo thay vì lặp phép đo

Giới hạn ở §12 nói về quan sát thụ động. Bây giờ xét một giao thức mạnh hơn trong khung chuẩn một chiều. Ở mỗi phía, đầu ra là e(α,θ) = α(1 − 2|θ − 1/2|). Giả sử có thể làm hai thí nghiệm trên hai bản tương đương của trạng thái ban đầu, hoặc phục hồi đúng trạng thái ấy giữa hai lần đo.

| Thí nghiệm | Thay đổi | Đầu ra |
| Đọc cường độ | Giữ α, đặt θ = 1/2 | α |
| Đọc cấu trúc | Đặt α = 1, thay θ gốc bằng θ/2 | θ |

Trong lần hai, θ/2 thuộc [0; 0,5], nên 1 − 2|θ/2 − 1/2| = θ. Làm trên cả hai phía cho hai cặp số thực, tức khôi phục bốn tọa độ vô hướng. Dữ liệu này xác định Q. Đó là kết quả có điều kiện về giao thức được định nghĩa, không phải khả năng mặc định của một cảm biến.

## Một phép kiểm tra đối chứng

Nếu thực hiện liên tiếp mà không phục hồi, bước đầu đã thay cấu trúc cũ bằng 1/2. Khi đó bước thứ hai sẽ đọc lại 1/2 dù cấu trúc ban đầu là gì. Một quy trình gần giống về câu chữ đã mất đúng thông tin cần lấy.

## Thời gian có tự sinh thông tin không?

Gọi U là bước cập nhật xác định. Nếu o(s) = o(t) luôn kéo theo o(U(s)) = o(U(t)), quy nạp cho thấy hai lịch sử quan sát trùng nhau ở mọi thời điểm. Kéo dài lịch sử, kể cả vô hạn, không giải bài toán phân biệt hai trạng thái ấy.

Nếu không có giả thiết ổn định đó, kết luận có thể sai. Một thiết bị chỉ đọc bit đầu của cặp (a,b) không biết b. Nếu sau bước đầu thiết bị hoán đổi hai bit, lần đọc sau cho biết b. Đây là phản ví dụ toán học, không phải mô hình động lực mặc định của Nullivance.

:L27–L30. Cặp phép đo chính xác khác với hai phép đo đã cắt ngưỡng hoặc có sai số.

---

# 13a   Nhận biết Q và khôi phục trạng thái

Trở về khung G bất kỳ với d ≥ 1. Mỗi phía có cấu trúc x trong khối K = [0,1]^d, điểm trung tính η và cường độ α. Đo trên hai bản tương đương, giữ số thực chính xác. Phép thứ nhất đưa cấu trúc về η. Phép thứ hai đưa cường độ về 1 và chia đôi từng tọa độ cấu trúc gốc. Cả hai phép đều giữ trạng thái trong miền hợp lệ.

> Viết g(x) = Φ(x/2). Dữ liệu của mỗi phía là (α, g(x)). Gọi R là cặp dữ liệu của hai phía.

## Định lý 6b · Hai điều kiện cần và đủ

**Nhận biết Q.** Có bộ giải mã Q từ R khi và chỉ khi với mọi x thuộc K, g(x) = g(η) kéo theo x = η. Chỉ giá trị tại điểm trung tính cần nhận diện được nguồn duy nhất.

**Khôi phục trạng thái.** R đơn ánh khi và chỉ khi g đơn ánh trên cả K. Ở đây “khôi phục” nghĩa là xác định duy nhất trên ảnh, không đòi thuật toán số hữu hạn.

## Chứng minh

Nếu điều kiện thứ nhất đúng, kiểm tra từng phía: α = 0 và phản hồi khác g(η). Hai phía đều qua kiểm tra khi và chỉ khi Q đúng. Nếu điều kiện sai, chọn x khác η cho cùng phản hồi. Dùng hai phía giống nhau, cường độ bằng 0 và cấu trúc x ở trạng thái thứ nhất, η ở trạng thái thứ hai. R như nhau nhưng Q khác nhau.

Nếu g đơn ánh, bằng nhau của R cho hai cường độ bằng nhau và buộc từng cặp cấu trúc bằng nhau. Ngược lại, nếu x và y khác nhau cho cùng phản hồi, đặt chúng lần lượt ở cả hai phía với cường độ bằng 0. Hai trạng thái khác nhau sinh cùng R. Thêm ảnh ban đầu cũng không phân biệt được cặp này: cả hai ảnh đều bằng (0,0).

:L68–L70. Mệnh đề cuối về việc bổ sung ảnh ban đầu là hệ quả trên giấy của cùng phản ví dụ. Không giả định khả năng can thiệp có sẵn ở thiết bị thật.

---

# 13b   Ba khung, ba mức phân biệt

Ở một chiều, đặt h(x) = 1 − 2|x − 1/2|. Ba hàm Φ dưới đây đều nhận giá trị trong [0,1], đối xứng khi thay x bằng 1 − x và bằng 1 tại x = 1/2. Vì thế cả ba đều là khung hợp lệ. Trên nửa trái của đoạn, h(x/2) = x.

@responses

| Φ(x) | g(x) = Φ(x/2) | Biết Q | Khôi phục |
| 1 | 1 | Không | Không |
| abs(2h(x) − 1) | abs(2x − 1) | Có | Không |
| h(x) | x | Có | Có |

**Khung phẳng.** Hai cường độ vẫn đọc được, nhưng thay cấu trúc không làm thay đổi phản hồi. Đối xứng và chuẩn hóa tại trung tính không tự bảo đảm quan sát được cấu trúc.

**Khung gấp.** Đáp ứng bằng 0 duy nhất ở 1/2. Hai cực 0 và 1 lại cùng cho 1. Với cường độ bằng 0, người quan sát biết chính xác một phía có khác trung tính hay không nhưng không luôn biết nó nằm ở cực nào. Áp dụng Định lý 6b cho cả hai phía cho sự phân biệt nghiêm ngặt giữa hai nhiệm vụ.

**Khung chuẩn.** Đáp ứng là hàm đồng nhất. Trường hợp §13 đạt yêu cầu mạnh nhất. Vị trí trung tính có phản hồi khác nhau trong ba biểu đồ; bộ giải mã phải biết khung đang dùng.

:L28–L29, L69–L73. abs là trị tuyệt đối. Hình biểu diễn g sau can thiệp, không biểu diễn Φ và không phải số đo thực nghiệm.

---

# 13c   Khi sai số làm hai câu trả lời chồng lên nhau

Cho o(s) là một họ số thực với chỉ số i. Dụng cụ có thể trả bất kỳ y nào sao cho |y(i) − o(s)(i)| ≤ ε trên mọi tọa độ, với ε ≥ 0 đã biết. Không giả định phân phối xác suất. Một quy tắc đáng tin trên toàn miền phải trả đúng P(s) với mọi s và mọi y hợp lệ của s.

## Định lý 6c · Khoảng cách cần vượt qua

> Có quy tắc như vậy khi và chỉ khi với mỗi s thỏa P và t không thỏa P, tồn tại i sao cho |o(s)(i) − o(t)(i)| > 2ε.

**Cần.** Nếu mọi khoảng cách tọa độ của một cặp trái P đều không quá 2ε, chọn y(i) là trung bình của hai giá trị. Cùng bản đo phù hợp với cả hai trạng thái; một quy tắc không thể trả hai phán quyết trái nhau.

**Đủ.** Trả đúng nếu tồn tại một trạng thái thỏa P phù hợp với y. Nếu nguồn thực thỏa P, nó là nhân chứng. Nếu nguồn không thỏa P mà có nhân chứng như vậy, bất đẳng thức tam giác chặn mọi khoảng cách bởi 2ε, trái với điều kiện. Với dữ liệu không thể sinh ra, quy tắc không bị ràng buộc.

@noise

Định lý dùng điều kiện tồn tại một tọa độ cho từng cặp; không cần lấy giá trị lớn nhất trên một họ vô hạn. Nó cũng không cung cấp phép tìm nhân chứng hữu hạn. Ở ε = 0 ta trở lại tiêu chuẩn cùng quan sát của §09.

:L74. Các khoảng sai số đóng và các số đo là số thực. Khi yêu cầu bản ghi hữu tỉ hoặc có nhiễu phụ thuộc giữa các kênh, điểm giữa có thể không còn là dữ liệu hợp lệ.

---

# 13d   Một giới hạn và cách tránh nó

Áp dụng §13c cho bốn số của R, dùng cùng cận ε trên cả bốn tọa độ. Không đổi khung khi so sánh hai trạng thái.

## Hệ quả 6d · Không thể luôn đúng trên toàn miền

Với mỗi ε > 0, lấy δ = min(ε,1). Chọn cùng một cấu trúc khác trung tính ở cả hai phía và giữ nguyên nó trong cả hai trạng thái. Trạng thái s có hai cường độ bằng 0. Trạng thái t có hai cường độ cùng bằng δ. Chỉ s thỏa Q.

Hai số đo cấu trúc không thay đổi; hai số đo cường độ chỉ lệch δ. Không tọa độ nào lệch hơn 2ε. Theo Định lý 6c, không có bộ giải mã luôn đúng. Kết quả áp dụng cả khi g đơn ánh và không dựa vào tính liên tục của Φ.

## Mệnh đề 6e · Một miền có bảo đảm

Hạn chế trước các trạng thái có thể xảy ra. Trên mỗi phía đòi hai điều kiện:

| Đại lượng | Khoảng cách được bảo đảm |
| Cường độ | Hoặc α = 0, hoặc α > 2ε. |
| Phản hồi cấu trúc | Nếu x khác η thì độ lệch giữa g(x) và g(η) lớn hơn 2ε. |

Xét hai trạng thái trái Q. Trạng thái không Q có một phía vi phạm. Nếu cường độ khác 0 thì chính số đo cường độ phân biệt chúng. Nếu cường độ bằng 0 thì cấu trúc phải trung tính, trong khi cùng phía của trạng thái Q khác trung tính. Điều kiện thứ hai tạo ra khoảng cách cần thiết. Áp dụng Định lý 6c.

Ví dụ với g(x) = x và ε = 0,05, cho phép α bằng 0 hoặc từ 0,2 trở lên; x bằng 0,5 hoặc thuộc [0; 0,3] hay [0,7; 1]. Miền này chứa cả trạng thái Q và không Q. Bỏ cam kết về miền thì không được dùng bảo đảm này.

:L75, L83–L84. Điều kiện trên là đủ, không khẳng định cần. Nếu miền rỗng, mệnh đề đúng rỗng; để chứng nhận dữ liệu phải kiểm tra tồn tại trạng thái phù hợp.

---

# 13e   Phép đo có làm mất điều cần biết?

Giả sử chỉ cần biết trạng thái ban đầu có phải A hay không. X và Y trả một bit theo bảng. Một chiến lược là cây hữu hạn: hoặc dừng và trả một bit, hoặc chọn một phép đo, đọc kết quả và đi vào cây con tương ứng. Không cho phép quay lại gốc bằng một bản sao khác.

| Trạng thái | Là A? | X | Y |
| A | Có | 0 | 0 |
| B | Không | 1 | 0 |
| C | Không | 0 | 1 |

## Mệnh đề 6f · Từng cặp và một chiến lược chung

Mỗi cặp phân biệt được nếu biết trước cần phân biệt cặp nào. X tách A khỏi B, Y tách A khỏi C; cả hai tách B khỏi C. Bây giờ giả sử ngay sau mỗi lần đọc, cả ba trạng thái đều chuyển về A.

**Không cây nào đúng trên cả ba trạng thái.** Dừng ngay cho câu trả lời cố định. Hỏi X trước thì A và C cho cùng bit và chuyển đến cùng trạng thái. Dù cây con sâu bao nhiêu, kết quả sau đó vẫn giống nhau. Hỏi Y trước thất bại trên A và B. Ba trường hợp đã xét hết mọi nút gốc.

**Đối chứng.** Nếu phép đo giữ nguyên trạng thái, hỏi X rồi hỏi Y khi X trả 0. Chỉ kết luận A khi hai lần đều trả 0. Những câu trả lời tức thời trong bảng không thay đổi; quy tắc chuyển trạng thái đã thay đổi.

## Hệ quả cho phương pháp nghiên cứu

Không được yêu cầu mọi chứng cứ thất bại phải là một cặp cố định bất khả phân biệt dưới mọi thí nghiệm. Ở đây, chứng cứ phải xét từng lựa chọn đầu tiên. Sontag [15, Ví dụ 6.1.7] phân biệt thử từng cặp với một dãy đầu vào định trước. Ở đây, ngay cả cây thích nghi cũng thất bại. Cây đo thích nghi cũng có tiền lệ trong kiểm thử máy trạng thái [16].

:L76–L78. Trong mã, true là X, false là Y. Bài toán ở đây phân loại một thuộc tính ban đầu, không phải nhận dạng toàn bộ trạng thái cuối. Đây là mô hình ba trạng thái, không phải động lực mặc định của α/Θ.

---

# 14   Từ sai số đến quyền kết luận

Với trạng thái vô hướng cố định, x gồm hai cường độ rồi đến hai tọa độ cấu trúc. Bản đo j cho bốn số hữu tỉ y và một cận sai số không âm ε. Mỗi tọa độ i phải nằm trong [yᵢ − ε, yᵢ + ε] và [0,1]. Các bản đo cùng ràng buộc một x, không có phương trình nối chéo. Lấy giao theo từng tọa độ.

## Bốn phán quyết không phải bốn chân trị

| Tìm được x có Q? | Tìm được x không Q? | Phán quyết về dữ liệu |
| Có | Không | Xác nhận Q |
| Không | Có | Bác bỏ Q |
| Có | Có | Chưa phân định |
| Không | Không | Không có trạng thái phù hợp |

B là hai chiều bằng chứng cùng đạt tại một định giá. “Chưa phân định” ở đây là có hai trạng thái có thể khác nhau về Q. Hai khái niệm không hoán đổi được.

## Vì sao có phép thử hữu hạn?

Cường độ chỉ cần so với mốc 0; cấu trúc chỉ cần so với 1/2. Trong một khoảng đóng hợp lệ, nếu có điểm khác mốc thì ít nhất một đầu mút khác mốc. Nếu có điểm bằng mốc, dùng mốc ấy. Thử hai đầu và mốc trên mỗi tọa độ, rồi loại những ứng viên không nằm trong giao. Danh sách tham chiếu có 3⁴ = 81 mục trước khi lọc, không nhất thiết là 81 điểm khác nhau.

Vì các ràng buộc độc lập theo tọa độ, ghép đại diện của mỗi phía bảo toàn đúng bốn phép so sánh làm nên Q. Đó là lý do mã hữu tỉ có thể chứng nhận một kết luận về mọi trạng thái thực phù hợp. Không thể dùng lý lẽ này cho một thuộc tính bất kỳ hay tự thêm quan hệ x₁ + x₂ = 1.

Nếu hai cường độ đã bị buộc bằng 0, một cấu trúc cố định bằng 0 và cấu trúc còn lại nằm trong [0,4; 0,6], thì cả 0,4 và 0,5 đều có thể. Thu hẹp khoảng cuối về [0,4; 0,45] sẽ xác nhận Q.

:L31–L32, L63. Ví dụ cuối minh họa một hộp, không giả định một lần đo duy nhất sinh đúng hộp đó. Bài toán dùng bản đo hữu tỉ, khác với nhiễu thực ở §13c.

---

# 15   Ba cách gặp vô hạn

## Tiền đề, đối tượng và thời gian

Một tập tiền đề vô hạn, một miền đối tượng vô hạn và một chuỗi quan sát vô hạn không phải cùng một bài toán. Tính compact ở §06 không bảo đảm rằng một phép đo ngày càng chính xác sẽ cho câu trả lời sau hữu hạn bước.

**Đối tượng.** Trên miền hữu hạn khác rỗng, lượng từ tồn tại lấy max của mức thuận và min của mức nghịch; lượng từ phổ quát làm ngược lại. Ngôn ngữ được kiểm có chữ ký cố định, không ký hiệu hàm, đẳng thức cổ điển. Hệ bảng mở rộng đã sửa bảo đảm tính đúng đắn và đầy đủ cho các nhánh hợp thức. Không được thay định lý ấy bằng khẳng định rằng mọi vết phát lại đóng đều chứng minh nhánh đã cụ thể hóa vô nghiệm: đã có phản ví dụ.

**Miền vô hạn.** Ở ngưỡng 1, cho mức thuận chạy trên [0,1). Cận trên đúng là 1, song không phần tử nào đạt. Chiếu sau khi lấy cận trên cho 1; chiếu từng phần tử rồi lấy cận trên chỉ cho 0. Cần điều kiện bổ sung cho phép chuyển đổi. Tính đúng khi bộ kiểm tra hữu hạn cho đẳng thức trả kết quả không cho ta bộ quyết định trên miền vô hạn với vị từ tùy ý.

**Thời gian.** Các khoảng [0,1/k] với k = 1,2,… có giao đúng bằng {0}. Mọi đoạn đầu hữu hạn vẫn chứa số dương. Dù cả dòng dữ liệu xác định được số 0, không một đoạn đầu nào chứng nhận đẳng thức đó.

## Khi nào dừng được?

Xét một lịch sử khớp cùng một trạng thái vô hướng s và một ngưỡng hữu tỉ τ > 0 bằng max(α thuận, α nghịch) của s. Quy tắc resolutionReady cho danh sách [τ] trả đúng khi và chỉ khi có một bản đo mà cận dưới intensityFloor bằng τ. Cận này là max(y thuận − ε, y nghịch − ε), với y là hai số đo cường độ của bản ghi đó. Đây là tương đương dưới giả thiết về s, không phải cách tự biết giá trị thật. Nếu biết trước bit tiếp xúc lặp từ đầu với chu kỳ dương không quá B, xét B vị trí là đủ. Nếu chỉ biết “có chu kỳ”, N lần không chạm vẫn khớp cả dãy im lặng lẫn dãy lần đầu chạm tại chỉ số N, chu kỳ N + 1.

:L33–L39. L40 chỉ bảo đảm tính đúng của kết quả được trả về ở mảnh đẳng thức trên miền hữu hạn đã chỉ định. B là cận cho trước, không suy ra từ đoạn đầu.

---

# 16   Khi nào được phép quên tương quan?

Câu hỏi ở §11 so sánh hai định giá, dùng nhiều ngưỡng. Ở đây ta so sánh hai tập định giá, dùng một ngưỡng. Cho A là tập nguyên tử hữu hạn, C khác rỗng và nằm trong hộp [L,U] gồm các khoảng độc lập trên từng tọa độ. Hỏi một công thức có dấu có đúng ở mọi phần tử hay không.

## Định lý 7 · Hai mẫu bit

Việc thay C bằng cả hộp giữ nguyên câu trả lời cho mọi công thức có dấu trên A khi và chỉ khi trong C có một định giá cùng mẫu bit với L và một định giá cùng mẫu bit với U trên A. Không cần chứa đúng hai góc số thực. Hai nhân chứng có thể khác nhau.

**Đủ.** Mỗi bit đầu ra là một hàm không giảm theo các bit đầu vào: phủ định chỉ đổi chỗ hai phía. Kiểm tra đạt ngưỡng trên cả hộp chỉ cần góc dưới; kiểm tra chưa đạt chỉ cần góc trên. Nhân chứng trong C chuyển câu trả lời phổ quát sang góc tương ứng. Chiều ngược do C nằm trong hộp.

**Cần.** Mỗi tọa độ có thể được hỏi bằng mức thuận của một literal: p hoặc ¬p. Nếu thiếu mẫu dưới, mỗi phần tử của C phải đạt ở ít nhất một vị trí mà L chưa đạt. Lấy tuyển các literal tại các vị trí ấy: T⁺ của tuyển đúng khắp C nhưng sai tại L. Nếu thiếu mẫu trên, mỗi phần tử của C bỏ lỡ một vị trí đạt ở U. Lấy hội các literal tương ứng: T⁻ của hội đúng khắp C nhưng sai tại U. Tập chỉ số cần ghép không rỗng trong từng trường hợp, vì C khác rỗng và nằm trong hộp.

## Một mất mát nhìn thấy được

C gồm (1,0) và (0,1), τ = 0,5. Hai điểm đều ủng hộ p ∨ ¬p. Hộp bao nhỏ nhất chứa cả (0,0) nên không bảo đảm điều đó. Trái lại, hai điểm (0,1) và (0,25; 0,75) cùng cho bit 01 như hai góc của hộp hẹp tương ứng. Không góc nào là một điểm đã cho.

:L41–L42. Tập C không nhất thiết hữu hạn. Hai mẫu có thể thay đổi khi đổi ngưỡng. Xem §16a về L43–L44 và giới hạn của chứng minh.

---

# 16a   Điều gì thay đổi khi có vô hạn nguyên tử?

Định lý 7 giới hạn số nguyên tử chứ không giới hạn số định giá. Sự phân biệt này quan trọng vì một công thức trong ngôn ngữ đang xét chỉ nhắc hữu hạn nguyên tử.

## Mệnh đề 7a · Mỗi công thức đúng, không có mẫu chung

Đánh số nguyên tử từ 0. Trong hộp B, mọi mức nghịch bằng 0, mỗi mức thuận có thể lấy bất kỳ giá trị nào trong [0,1]. Tập C gồm những định giá trong B bằng (0,0) kể từ một chỉ số nào đó. Định giá toàn 0 thuộc C. Cố định 0 < τ ≤ 1.

| Mệnh đề | Kết quả |
| Mọi công thức hữu hạn có dấu được bảo toàn khi thay C bằng B | Đúng |
| Có một phần tử C khớp mẫu trên ở tất cả nguyên tử | Sai |

**Chứng minh.** Với công thức φ, quy nạp theo cây để lấy N lớn hơn mọi chỉ số xuất hiện. Ở nút nhị phân lấy số lớn hơn của hai cận con. Cho v trong B, đặt các cặp từ N trở đi về (0,0). Định giá mới thuộc C, còn giá trị φ không đổi. Vì vậy một phản ví dụ trong B luôn cho một phản ví dụ trong C. Chiều ngược do C nằm trong B.

Nhưng mọi phần tử C đều có một vị trí mà mức thuận bằng 0, trong khi mức thuận tại góc trên là 1. Không thể có một nhân chứng chung. Lỗi khi mở rộng Định lý 7 là đổi “với mỗi công thức, có một nhân chứng” thành “có một nhân chứng cho mọi công thức”.

## Trở lại bảng hữu hạn

Với bảng hữu tỉ, L43 bảo đảm tính hợp lệ của kết quả khi mọi dòng nằm trong hộp và hai dòng biên dùng để kiểm biểu diễn đúng các đầu mút. Hai dòng biên này không nhất thiết là hai dòng dữ liệu gốc. L44 chứng minh tính nhỏ nhất của hộp dựng theo đặc tả. Hai phát biểu về thuật toán không thay thế định lý ngữ nghĩa cho C bất kỳ.

:L43–L44, L80–L81. Trong L81 chỉ cần chỉ ra vắng mẫu thuận toàn cục; do đó mẫu hai phía toàn cục cũng vắng.

---

# 17   Bộ nhớ nào đủ cho câu hỏi nào?

Hai dòng số có thể mô tả hai khả năng thay thế nhau, hoặc hai điều kiện cùng ràng buộc một đối tượng. Trường hợp đầu lấy hợp các tập khả thi. Trường hợp sau lấy giao. Chỉ định dạng tệp không cho biết người đo có quyền chọn phép nào.

## Một quá trình kiểm tra có thể truy về nguồn

Nếu mọi dòng là các khoảng độc lập của cùng trạng thái, giữ cận dưới lớn nhất và cận trên nhỏ nhất trên từng kênh. Một cận dưới vượt cận trên cho hai dòng làm chứng. Khoảng bị đảo ngay trong một dòng là lỗi dữ liệu đầu vào, không phải xung đột giữa hai dòng hợp lệ.

@history
Ở hình trên, kênh nghịch luôn là [0,100]. Các số biểu diễn phần trăm đoạn đơn vị. Hai lịch sử đều có nghiệm. Cận chặt, dòng cung cấp cận và cả số dòng đều giống nhau. Do đó cùng bản lưu vẫn cho phép tiếp tục thêm phép đo đúng, nhưng không biết cận dưới của dòng thứ hai ban đầu là 30 hay 35.

## Vì sao đây vẫn là lý thuyết nhận biết?

Lấy S là các lịch sử được chấp nhận, o là bản lưu và P là “lịch sử ban đầu đúng bằng A”. Hình cho hai phần tử cùng o nhưng trái P. Định lý 3 loại trừ mọi bộ giải mã chính xác chỉ đọc o. Mã hóa không nhập nhằng trên trạng thái không đồng nghĩa mã hóa không nhập nhằng trên lịch sử.

Khi có bản gốc độc lập, đối chiếu tuần tự tìm được vị trí khác đầu tiên, kể cả thiếu hoặc thừa. Hai bản cùng bị hỏng theo một cách vẫn có thể bằng nhau. Kiểm tra đẳng thức byte không xác thực được ai đã tạo dữ liệu.

:L45–L51, L64–L65. Các kết quả tiếp tục và khôi phục nói về chương trình Lean cùng kiểu gói được chỉ định, không phải chứng nhận cho mọi phần mềm lưu trữ.

---

# 18   So sánh trên cùng một câu hỏi

Khi hai hệ dùng cùng bảng phép nối nhưng hỏi hai quan hệ hệ quả khác nhau, gọi chúng “giống hệt” hay “hoàn toàn khác” đều quá rộng. Chúng tôi so lần lượt miền giá trị, phép nối, quan hệ suy ra và cách biết giá trị đầu vào.

## Logic cổ điển và Belnap–Dunn

Hạn chế các nguyên tử về T,F, bỏ ⊕ và xét hệ quả thuận thì thu lại hệ quả Boolean. Bỏ một trong hai điều kiện đầu là có vấn đề: T ⊕ F = N; còn nếu cho phép B,N thì phản mô hình ở §06 dùng được. Kết quả khôi phục cổ điển không có nghĩa mọi định lý cổ điển đều đúng trong toàn hệ.

FOUR với phủ định hoán đổi, hội và tuyển là phần đã biết của Belnap–Dunn [1]. Với các giá trị được chọn T,B, phép nhúng mảnh không đồng thuận bảo toàn và phản ánh hệ quả. Lean còn kiểm phiên bản có dấu của phép nhúng trong cách mã hóa FDE của dự án. Đó là định lý về hai đặc tả hình thức; việc nhận diện chúng với văn liệu là công việc khảo cứu.

## Song dàn và hệ quả có dấu

Arieli và Avron [2] xét song dàn logic với bộ lọc kép nguyên tố. Đặt Dτ là tập các cặp có t ≥ τ. Trong hình vuông của ta, Dτ thỏa tiêu chuẩn ấy. Phép đồng thuận cũng là một phép quen thuộc [3]. Vì vậy không có cơ sở nhận bảng bốn giá trị, phép đồng thuận hay tính đầy đủ của một hệ FOUR nói chung là phát hiện riêng.

Nhưng T⁻ không đóng lên theo thứ tự thông tin: (0,0) thỏa T⁻, còn điểm cao hơn (1,1) thì không. F⁻ cũng vậy. Không thể coi chính hai tập này là những bộ lọc kép nguyên tố theo cùng tiêu chuẩn. Điều này không loại trừ mọi phép dịch sang một ngôn ngữ khác.

Có thể mã hóa bốn dấu bằng hai trạng thái đạt/chưa đạt của phía thuận nếu cho phép đổi φ thành ¬φ để hỏi phía nghịch. Mục đích bốn dấu là làm rõ quy tắc, không phải bốn bit độc lập.

:L14–L19; [1–3]. Quan hệ unsigned trong đối chiếu này chỉ nói về việc bảo toàn T⁺.

---

# 19   Khác ở đâu, và không khác ở đâu?

## Logic mờ hai chiều

Trong phần mệnh đề chung, các mệnh đề về phủ định, hội và tuyển ở §04 có cùng công thức tọa độ với các mệnh đề tương ứng trong logic Gödel nghịch nhất quán của Bílková và cộng sự [4, Định nghĩa 4]. Không nên lấy một mô hình mờ một chiều làm đại diện cho cả lĩnh vực. Hệ kia còn có cấu trúc kéo theo và toán tử tình thái mà lõi này không có. Nghiên cứu về các quan hệ hệ quả sinh bởi bộ lọc [5] cũng đi xa hơn việc chọn một ngưỡng duy nhất.

Trong Nullivance, T⁻p là một yêu cầu bên ngoài công thức. Không tồn tại công thức ψ sao cho T⁺ψ biểu diễn T⁻p trên mọi định giá FOUR. Đặt mọi nguyên tử bằng B: quy nạp cho mọi công thức giá trị B, nhưng T⁻p sai. Đây là khác biệt giữa hỏi và diễn đạt bên trong, không phải tuyên bố rằng hệ khác không thể nói tới bằng chứng nghịch.

## Khả năng biết và thông tin hữu hạn

Định lý 3 là tiêu chuẩn phụ thuộc hàm. Baltag và van Benthem [6] xét thêm phụ thuộc liên tục và liên tục đều trong không gian có tôpô. Vickers [7] nghiên cứu quan sát hữu hạn qua các tập mở; xem thêm [19] về kiểm chứng hành vi. Genin và Kelly [8] đặt câu hỏi kiểm chứng trong mô hình thống kê. Ở đây chúng tôi không suy ra tính liên tục, xác suất sai hay tốc độ học chỉ từ việc một bộ giải mã tồn tại.

## Vì sao hai góc không phải nguyên lý thứ tự mới?

Đặt S là tập mẫu bit có thật, I là đoạn bit giữa mẫu dưới l và mẫu trên u. Với S nằm trong I, hai tập tương đương Egli–Milner đúng khi S chứa l và u: muốn có phần tử của S dưới l phải lấy chính l, và đối ngẫu với u. Chiều ngược dùng hai đầu mút làm nhân chứng. Xem [9, sau (4.4)]. Điều đáng kiểm ở §16 là chính ngôn ngữ nhỏ đang dùng đã đủ dựng công thức phân biệt khi một mẫu vắng mặt.

:L10, L41–L42. So sánh với thứ tự Egli–Milner là lập luận trên giấy. Nó không phải một định lý Lean riêng.

---

# 20   Từ câu hỏi tĩnh đến chiến lược đo

## Thay đổi nhỏ trong hợp đồng thí nghiệm

Ở §13, có thể lấy hai bản sao giống nhau. Cả hai phép đọc đều liên quan trực tiếp đến mẫu gốc. Bây giờ chỉ còn một mẫu. Giá trị đọc ở lượt sau phụ thuộc cả vào mẫu ban đầu lẫn vào việc ta đã chọn đo gì trước đó.

Gọi s₀ là mẫu đầu, s là trạng thái hiện tại. Sau một lịch sử h, giữ tập B(h) gồm các cặp (s₀,s) có thể đã tạo ra lịch sử ấy. Ban đầu ta có các cặp (s₀,s₀) thuộc miền cho trước. Khi chọn cổng q và nhận y, ta giữ những cặp cho phép trả y, rồi thay s bằng từng trạng thái kế tiếp được phép.

~B(h,q,y) = { (s₀,t) : có (s₀,s) trong B(h),
~              y hợp lệ tại (s,q) và t là trạng thái kế tiếp hợp lệ }.

Tập rỗng: lịch sử không phù hợp mô hình. Tập có phần tử: chỉ được dừng với một nhãn nếu tất cả các thành phần s₀ trong tập có cùng nhãn. Không được thay câu hỏi Q(s₀) bằng Q(s).

## Thứ tự lựa chọn

Ta chọn hành động trước, nhận phản hồi sau. Hành động kế tiếp chỉ phụ thuộc phản hồi đã thấy. Nếu y có thể do nhiều sai số tạo ra, chiến lược phải xử lý tất cả. Không có quyền nhìn trạng thái sau khi chuyển rồi mới chọn nhánh cho cùng y.

> Một phép đo tách được từng cặp riêng lẻ chưa chắc dùng được ở đầu một chiến lược chung.

Các mô hình sau cho phép trạng thái liên tục và số lần đo hữu hạn. Mỗi lần đo tốn một lượt, kể cả khi bỏ qua phản hồi. Một lịch định trước có thể dừng sớm nhưng không được đổi hành động tiếp theo theo kết quả đo. Xem [17, 21] về cây phân biệt.

:Đây là mô tả tập các khả năng, không phải cấu trúc dữ liệu thực thi. Lean kiểm tra tính đúng của chiến lược bằng đệ quy trên cây. Xem thêm [21, §3.1] và [22].

---

# 21   Khi nào phải hỏi câu thứ hai tùy câu đầu?

## Đo đúng kênh trước khi thông tin bị xóa

Mỗi phía có cường độ α và cấu trúc vô hướng θ. Trung tính là θ = 1/2. Trên phía thuận, α luôn bằng 0. Đặt a = α nghịch, d = |θ nghịch − 1/2|. Cho 0 < δ ≤ 1/2. Mẫu thuộc đúng một trong hai lớp sau.

| Lớp | Cam kết về mẫu | Q gốc tương đương |
| θ thuận ≤ 1/2 − δ | d > 0; a = 0 hoặc a ≥ δ | a = 0 |
| θ thuận ≥ 1/2 + δ | a = 0; d = 0 hoặc d ≥ δ | d > 0 |

Mỗi lần đọc một đại lượng, cả phía chứa nó bị đặt lại về (0,1/2). Mọi phản hồi có thể sai tối đa ε ≥ 0. Muốn biết nên đọc a hay θ nghịch, trước hết hãy đọc θ thuận. Khi 2ε < δ, so phản hồi với 1/2 đủ để biết lớp.

Trong lớp đầu, đọc a và chấp nhận Q nếu phản hồi dưới δ/2. Trong lớp sau, đọc θ nghịch và chấp nhận nếu phản hồi cách 1/2 hơn δ/2. Như vậy hai lượt đủ.

## Tại sao lịch cố định thất bại?

Ở lớp đầu, hai mẫu cùng θ nghịch nhưng khác a buộc phải đọc a trước khi phía nghịch bị xóa. Ở lớp sau, một cặp cùng a nhưng khác θ nghịch buộc phải làm ngược lại. Lịch cố định không thể thỏa cả hai. Đọc thêm sau khi xóa không giúp. Khi 2ε ≥ δ, cặp có d bằng 0 và δ trong lớp sau còn có chung phản hồi ở trung điểm ngay cả khi chọn đúng đại lượng.

> Có cây thắng trong k lượt khi và chỉ khi k ≥ 2 và 2ε < δ.

Nếu bỏ cam kết giữa hai phía, cả hai cặp có thể dùng cùng một phía thuận. Khi đó không còn tín hiệu định tuyến và thậm chí đo chính xác cũng chưa đủ.

:M01–M03. Kết luận về thích nghi gắn với phép xóa và miền tiên nghiệm này, không tự chuyển sang thiết bị khác.

---

# 22   Đo phía này, đổi phía kia

## Khi tín hiệu chưa đủ mạnh

Giữ hai cam kết phía nghịch ở §21 nhưng cho θ thuận ban đầu đúng bằng 0 hoặc 1. Mỗi lần đọc phía thuận, ngoài việc xóa phía ấy, thiết bị thay a bằng F(a), thay θ nghịch bằng 1/2 − J(d). Hai hàm không giảm, giữ 0, nhận giá trị từ 0 đến 1/2 với đầu vào không âm. Kể cả khi phía thuận đã bị xóa, hỏi lại vẫn tác động phía nghịch. Đọc trực tiếp phía nghịch xóa cả hai phía.

Viết t(U) là số lần lặp dương nhỏ nhất để U lặp trên δ cho giá trị lớn hơn 2ε; nếu không có thì ghi vô hạn. Mỗi nhánh có thể cần chờ một khoảng khác nhau. Ngân sách tối thiểu trong trường hợp xấu nhất là:

> K = 1 + max(t(F), t(J)).

Một lượt cuối dùng để đọc phía nghịch. Nếu cả hai thời điểm hữu hạn, phản hồi đầu đủ tách 0 và 1. Dùng nó để chọn hàm cần theo dõi. Tính không giảm bảo đảm mọi mức ban đầu ít nhất δ đều vượt cận khi mức δ vượt cận.

Ở chiều ngược lại, so mức 0 với mức δ trên đúng kênh cần biết trong từng lớp. Đọc sai kênh xóa mất cơ hội. Đọc đúng nhưng quá sớm cho phép đối thủ trả trung điểm. Những lần đọc phía thuận không phân biệt được hai mẫu cùng lớp.

## Minh họa bằng số

Chọn F(x) = min(2x,1/2), J(x) = min(4x,1/2), δ = 1/64, ε = 1/16. Cần vượt 1/8. F lặp ba lần mới bằng 1/8, lần thứ tư mới vượt. J cần hai lần. Do đó nhánh nhanh dùng 3 lượt, nhánh chậm dùng 5 lượt.

Nếu thay F bằng hàm luôn trả 0, hai mức ở nhánh đó nhập hẳn sau xung đầu. Không tìm thấy tín hiệu trong k bước nói chung không đủ kết luận mất vĩnh viễn; ở đây có bằng chứng mạnh hơn là hai trạng thái đã trùng nhau.

:M04–M06. Ví dụ F và J là phép tính minh họa trên giấy. Cận chi phí tính lượt đo, không phải số phép toán máy hoặc thời gian chạy.

---

# 23   Có thể biết hướng quá muộn

## Xung đúng khuếch đại, xung sai triệt tiêu

Đặt c = 1/4, 0 < δ ≤ c, ε ≥ 0. Mọi số đọc có thể sai tối đa ε. Biên độ x bằng 0 hoặc nằm trong [δ,c]. Hướng b là +1 hoặc −1. Phía thuận là (0,0) hoặc (0,1) tương ứng. Phía nghịch là (a,θ) = (x,c−bx). Do c khác 1/2, Q gốc đúng khi và chỉ khi x = 0.

Nghe: đọc θ thuận rồi đặt phía thuận về (0,1/2). Xung u = ±1 cũng làm vậy, đồng thời thay phía nghịch bằng (z,c−z) với z = min(c,|a + u(c−θ)|). Phải chọn u trước khi nhận phản hồi. Đọc trực tiếp a hoặc θ nghịch xóa cả hai phía sau khi trả lời.

| Hướng gốc | Xung + | Xung − |
| + | min(c,2x) | 0 |
| − | 0 | min(c,2x) |

Khi 2ε ≥ δ, đọc trực tiếp ngay cho phép hai mẫu 0, δ cùng hướng trả chung trung điểm; xung sai làm chúng nhập một. Phải nghe trước. Sau xung đúng đầu tiên dùng xung +. Đọc a cuối cùng, chấp nhận Q khi y ≤ ε. Sau n xung, độ tách lớn nhất cho cặp ấy là min(c,2ⁿδ).

## Ba miền với η = 2ε

| Điều kiện | Ngân sách tối thiểu | Giữ mọi mẫu trước đọc cuối? |
| η < δ | Một lần đọc trực tiếp | Có |
| δ ≤ η < c | Nghe, n xung, đọc; n nhỏ nhất để 2ⁿδ > η | Không |
| c ≤ η | Không có ngân sách hữu hạn | Không có cây thắng |

Ở miền giữa, trước xung đầu tiên mọi lần nghe có thể cho cùng phản hồi trên hướng +. Chưa thể đọc cuối vì cặp 0, δ. Hai biên độ max(c/2,δ) và c khác nhau nhưng buộc nhập lại ở xung đầu vì bão hòa hoặc triệt tiêu. Giữ được nhãn không có nghĩa là giữ mọi khác biệt.

:M07–M09. Sau xung hai đầu ra chỉ còn phụ thuộc vào z. Đây không phải hệ có hai bậc tự do sau chuyển. Tiêu chí giữ mẫu ở đây dừng trước lần đọc phá hủy, khác §26.

---

# 24   Hai chiều và hai nguồn sai số

## Từ một đường cong đến một miền hai chiều

Đặt C = 1/2. Cố định phía thuận ở (0,0). Viết phía nghịch là (a,C−b), trong đó a và b thay đổi độc lập trong [0,C]. Ban đầu, mỗi tọa độ hoặc bằng 0 hoặc ít nhất δ, với 0 < δ ≤ C. Miền này chứa một hình vuông diện tích dương khi δ < C. Câu hỏi bây giờ là:

> Q(s₀) đúng khi và chỉ khi a₀ = 0 và b₀ khác 0.

Mẫu (0,δ) có Q, hai mẫu (0,0) và (δ,δ) không có Q. Chỉ đọc một tọa độ không đủ. Miền Q đúng nằm trên biên; không nên tưởng hai nhãn chia hình vuông thành hai vùng cùng có diện tích dương.

## Một lượt đo

| Bước | Quy tắc |
| Đọc | Cổng 0 đọc a, cổng 1 đọc b. Phản hồi thực lệch tối đa ε, không cắt về miền. |
| Biến đổi | Áp dụng G(x) = min(2x, 1/4 + x/2) cho từng tọa độ. Cổng 0 giữ thứ tự, cổng 1 đổi chỗ. |
| Nhiễu chuyển | Mỗi tọa độ sau chuyển có thể lệch tối đa ρ so với kết quả danh định, nhưng phải nằm trong [0,C]. |

ε và ρ đều không âm. Không cần giả thiết độc lập xác suất. Chiến lược phải đúng ngay cả khi các sai số phối hợp bất lợi. Đo để chờ vẫn làm mẫu thay đổi.

Không có sai số chuyển, G đảo được: với đầu ra y ≤ 1/3, lấy y/2; với y > 1/3, lấy 2y−1/2. Hoán đổi cũng đảo được. Khác với §23, hai bậc tự do được giữ qua bước danh định. Việc cả hai đầu ra sử dụng cả hai đầu vào sẽ được thêm riêng ở §26.

:M10–M11, M25–M26. Đây là giả thiết về thiết bị, không phải hệ quả từ FOUR. Đối chiếu [18] về phân biệt mô hình phi tuyến theo thời gian liên tục; ở đây thời gian rời rạc và ta phân loại trạng thái ban đầu.

---

# 25   Cửa sổ để nhận biết

Theo một tọa độ gốc qua các lần đổi cổng. Gọi L là đường đi cao nhất từ mức 0; H khởi đầu tại δ và đi xuống gần L nhất, sau khi gặp thì đi cùng L. Đặt L₀ = 0, H₀ = δ. Ở mỗi bước:

~L mới = min(C, G(L) + ρ)
~H mới = max(L mới, G(H) − ρ)
~Chỉ số n rõ khi Hₙ − Lₙ > 2ε.

Khi còn tách, mọi mẫu từ 0 nằm không cao hơn L và mọi mẫu từ mức dương nằm không thấp hơn H. Điều này theo tính không giảm của G và hai biên sai số. Sau khi gặp, H là lựa chọn hợp lệ của đối thủ, không còn là cận dưới của mọi đường dương.

@window

Hình 8. Chọn δ = ε = 1/16 và ρ = 1/64. Tính theo đơn vị 1/128, khoảng cách lần lượt là 8; 12; 20; 29; 21,5; 6,75; 0. Chỉ số 2, 3 và 4 rõ. Chỉ số 0 là lượt đầu tiên.

> Có chiến lược thắng trong k lượt đúng khi có ít nhất hai chỉ số rõ nhỏ hơn k. Lượt tối thiểu là chỉ số rõ thứ hai cộng một.

**Đủ.** Chờ bằng cổng 0. Lúc rõ đầu, đọc cổng 1 để biết b gốc có bằng 0 không bằng cách so với L + ε. Nếu có, trả sai. Nếu không, sau đổi chỗ cổng 1 theo dõi a gốc. Đọc nó tại chỉ số rõ thứ hai, trả đúng nếu phản hồi không vượt L + ε.

**Cần.** Cho ba mẫu §24 đi theo L và H. Khi chưa rõ, L + ε là phản hồi chung. Tại lần rõ duy nhất, mẫu có Q luôn trùng tọa độ được đọc với một trong hai mẫu còn lại. Giữ cặp này cho các phản hồi chung còn lại. Cây phải trả cùng đáp án cho hai nhãn khác nhau.

:M12–M16, M27–M33. Lịch có thể định trước. Nếu ρ > 0, từ n ≥ C/ρ thì L = C. Nếu ρ = 0, cuối cùng thắng đúng khi 2ε < C.

---

# 26   Nhận biết được nhưng vẫn mất chi tiết

## Giữ nhãn hay giữ mọi mẫu?

Trong cùng một cây đo, hai quỹ đạo có cùng lịch sử phản hồi đã trải qua cùng hành động. Nếu chúng khác nhãn gốc mà nhập cùng trạng thái, chúng có thể trả giống nhau đến cuối. Vì thế cây đúng luôn loại trừ kiểu nhập này. Yêu cầu mạnh hơn là loại trừ cả trường hợp hai mẫu gốc khác nhau nhưng cùng nhãn, tại mọi bước kể cả sau lần đọc cuối.

Với mô hình §24, giữ được mọi khác biệt đồng thời trả đúng Q khi và chỉ khi có hai chỉ số rõ trước khi hết ngân sách và thêm điều kiện: ρ = 0 hoặc δ = C.

Khi ρ = 0, bước danh định là đơn ánh. Khi ρ > 0 và δ < C, đặt tọa độ được hỏi đầu tiên bằng 0 ở cả hai mẫu. Dùng max(δ,C−ρ) và C cho tọa độ còn lại. Chúng khác nhau nhưng phản hồi 0 là chung và cả hai có thể chuyển đến cùng một điểm. Khi δ = C, chỉ còn bốn mẫu; nếu hai thời điểm rõ tồn tại thì hai thời điểm đầu đã rõ. Hai lần đọc có thể tách hai bit trước khi có va chạm.

## Khi cả hai đầu ra đều được trộn

Sau khuếch đại và định tuyến, gọi hai tọa độ là u,v. Thay chúng bởi (1−w)u + wv và wu + (1−w)v rồi mới cho sai số chuyển. Với 0 < w < 1/2, định thức là 1−2w > 0. Ảnh của toàn miền chứa hình vuông [w/2,(1−w)/2]². Nếu w = 1/2 thì hai đầu ra trùng nhau.

Mỗi tọa độ đổi tối đa w/2. Thắng ở mô hình cơ sở với sai số ρ + w/2 là đủ. Khi ρ ≥ w/2, thắng với ρ − w/2 là cần. Cả hai suy luận áp dụng cho chiến thắng thường và mạnh: giữ nguyên cây và thu hẹp tập đường đi. Không dùng cận trong nếu ρ < w/2.

:M15, M17–M21, M24. Đơn ánh của bước danh định không có nghĩa là khôi phục được điểm gốc từ các phản hồi. Với δ = 1/2, xem thêm M35 về hai lượt đầu.

---

# 27   Bốn lượt là đủ và cần trong ví dụ nào?

Chọn δ = ε = 1/16, ρ = 1/64, w = 1/128. Mỗi bước định tuyến theo cổng rồi trộn. Hai bán kính so sánh là 3/256 và 5/256. Bảng ghi khoảng cách H − L theo đơn vị 1/256; phải vượt 32 mới rõ.

| Chỉ số | 0 | 1 | 2 | 3 |
| Bài toán trong | 16 | 26 | 46 | 67,5 |
| Bài toán ngoài | 16 | 22 | 34 | 48,5 |

**Tại sao ba lượt không đủ?** Trong ba cột đầu, ngay cả bài toán trong chỉ có một chỉ số rõ. Mọi chiến lược cho mô hình trộn cũng phải thắng trước những chuyển trạng thái của bài toán trong. Điều đó là bất khả thi.

**Làm gì với bốn lượt?** Bài toán ngoài đã có hai chỉ số rõ. Chiến lược chịu được cả miền sai số rộng hơn này cũng chịu được phép trộn đã nêu.

| Lượt | Cổng | Quy tắc |
| 1 và 2 | 0 | Bỏ qua phản hồi, nhưng vẫn chuyển trạng thái. |
| 3 | 1 | Nếu y ≤ 31/256, dừng với Q sai. Nếu không, tiếp tục. |
| 4 | 1 | Trả Q đúng nếu y ≤ 51/256; ngược lại trả sai. |

Các ngưỡng là L + ε của bài toán ngoài. Đây là một chính sách đạt cận, không khẳng định duy nhất. Bán kính trong dương và δ < C, nên không có chiến lược hữu hạn nào vừa thắng vừa giữ được mọi mẫu.

> Không khôi phục được mọi chi tiết và không biết được câu trả lời là hai kết luận khác nhau.

:M22–M23 cho cận tối ưu và giới hạn bảo toàn. Bổ sung PrintedPolicy.lean kiểm tra cả hai ngưỡng của cây cụ thể này. Không có giả thiết xác suất.

---

# 28   Kết luận và ba nghĩa vụ tiếp theo

## Kết luận nào có thể dùng lại?

Một bản tóm tắt đủ hay thiếu phụ thuộc vào câu hỏi phải trả lời. Với công thức, lát cắt có thể giữ đúng các dấu ở một ngưỡng nhưng bỏ độ lớn. Với trạng thái ẩn, hai phép thử có thể xác định Q nhưng không xác định mẫu. Với quá trình động, một lịch sử có thể xác định Q ban đầu mặc dù một số mẫu cùng nhãn đã nhập lại. Ba kết quả dùng ba quan hệ tương thích khác nhau.

Kết quả thứ ba vẫn đúng sau khi viết Q thành một điều kiện trên hai bit, không cần giả định FOUR là nền tảng duy nhất có thể dùng. Điều này giới hạn tuyên bố về đóng góp của logic; nó cũng cho phép kiểm tra định lý động lực độc lập.

## I. Khi hai cận không khớp

Chọn δ = 1/2, ε = 0, w = 1/4, ρ = 1/8. Bán kính trong bằng 0 và bán kính ngoài bằng 1/4. Trong hai lượt, phép thử trong cho hai chỉ số rõ, phép thử ngoài chỉ cho một. Khoảng trống thuộc về cách đánh giá. Không thể dựa vào nó để kết luận không có chiến lược.

Thật ra hai lượt đủ trong ví dụ này. Đọc b chính xác. Nếu b = 0 thì Q sai. Nếu b = 1/2 thì sau đổi cổng và trộn, cổng 1 có giá trị danh định 1/8 + 3a/4. Với a = 0, đọc lần hai không vượt 1/4; với a = 1/2, kết quả ít nhất 3/8. Xem MixedGap.lean: kết quả riêng này không giải quyết trường hợp tổng quát.

Với tham số hữu tỉ cố định và số lượt hữu hạn, có thể tách các nhánh min, biểu diễn lịch sử bằng bất đẳng thức tuyến tính và khử lượng từ [24]. Phụ lục I giải thích vì sao. Phần còn thiếu là bộ kiểm tra gọn có chứng minh Lean cho phép trộn.

## II. Chứng cứ hữu hạn cho miền tương quan

Khi có thêm ràng buộc giữa các tọa độ, cần chứng minh miền khác rỗng, sau đó tìm hai mẫu bit hoặc công thức phân biệt. Không thay bất đẳng thức nghiêm bằng không nghiêm ở biên.

## III. Bộ nhớ tối thiểu cho các câu hỏi sau này

Hai lịch sử chỉ được gộp nếu mọi phần nối tiếp hợp lệ cho cùng kết quả cần giữ. Cần một cận dưới về số lớp phân biệt và một biểu diễn đạt cận. Khởi động lại đúng chưa chứng minh được tối ưu bộ nhớ.

:Ba nghĩa vụ còn mở. Không suy từ số lượt đo sang độ trễ phần cứng, khả năng nhận thức hay an toàn của hệ vật lý.

---

# A   Bản đồ nghiên cứu từ đầu

Các số dưới đây là bản ghi quyết định thiết kế (DR), không phải số định lý. Mỗi dòng trả lời một câu hỏi của chuyên khảo. Bảng kê nguồn đi kèm ghi mã băm cho từng tệp; bộ chỉ dẫn L trên các trang tiếp theo chọn các phát biểu được dùng trong lập luận.

| Bản ghi | Đối tượng và điều được phép suy ra |
| 0001–0006 | Chọn cú pháp, hai mức bằng chứng, bốn dấu, bảng phân tích và giao diện sinh. Phân biệt logic với giả thuyết về nguồn. |
| 0007–0020 | Lượng từ trên miền hữu hạn, đẳng thức, phép cụ thể hóa, tìm kiếm tiến triển. Một số đường chứng minh qua phát lại bị bác bỏ. |
| 0021–0026 | Miền tùy ý, chướng ngại tại cận trên và các lớp đẳng thức có bộ quyết định. |
| 0027–0039 | Tiêu chuẩn nhận biết, phép đo chủ động, sai số, lịch sử chung, nhân chứng và chứng cứ vô nghiệm nhỏ. |
| 0040–0071 | Điều kiện dừng, tiền tố sớm nhất, trích dẫn đúng lần xuất hiện của dữ liệu và số phép so sánh. |
| 0072–0085 | Giới hạn của mã tóm tắt hữu hạn, kiểm tra con trỏ và tệp lưu, liên hệ giữa bằng chứng và điều biết được. |
| 0086–0113 | Các phép thử ngưỡng rời rạc, họ đếm được, chứng cứ một phía, bộ đệm và tiếp tục tìm kiếm. |
| 0114–0136 | Sai số nhỏ dần, xử lý khi thiếu dữ liệu, chạm đúng ngưỡng, giới hạn của truy vấn hữu hạn. |
| 0137–0152 | Bộ sinh hữu hạn, chu kỳ, cận đã chứng nhận và chuyển kết quả qua quan hệ giữ dấu. |
| 0153–0186 | Sinh luồng, nhập từ nguồn ngoài, giải mã và phục hồi. Các thước đo công việc và nút danh sách còn sống phụ thuộc mô hình. |
| 0187–0191 | Hộp, tập tương thích, phản ví dụ, kiểm toán, mẫu bit và dựng hộp bao từ bảng. |
| 0192–0197 | Tệp byte, hợp hoặc giao theo ý nghĩa của dòng, cập nhật, khôi phục và giới hạn của lịch sử. |

:DR-0198–0201: phép đo phá hủy, kích hoạt chéo, dẫn hướng và động lực hai chiều (§§20–27). Xem [10–12] và [20].

---

# B   Phạm vi kiểm chứng và cách tái lập

## Mốc nguồn

Mã nguồn [20], commit 55bc550, Lean 4.32.1. Cổng kiểm tra lần theo 230 mô-đun từ gốc, chạy 64 tệp kiểm toán. Biên nhận kèm theo liệt kê 301 đầu vào và mã kết thúc của 66 lệnh. Đây không phải xác nhận bình duyệt.

Ở L01–L84, phần bổ sung FoundationProfile.lean nằm ngoài thư viện, gồm L52–L60 và L66–L84. Các mã M01–M40 là lựa chọn từ bốn mốc mới, không phải toàn bộ định lý của các mốc đó. MixedGap.lean kiểm tra phản ví dụ ở §28; PrintedPolicy.lean kiểm tra cây ở §27. Mỗi tệp có nhật ký cùng tên.

## Ranh giới

Các phụ thuộc logic của những mục L và M được in thuộc tập propext, Classical.choice, Quot.sound. Không suy rộng điều đó sang toàn bộ lịch sử thư viện; kiểm toán LibraryTrustValidation theo dõi riêng các phụ thuộc native. Chỉ mục khớp tên không tự chứng nhận mọi diễn giải bằng lời.

## Chạy lại

Tải đúng mã [20], giữ xuống dòng LF. Từ thư mục gốc của mã, dùng Python 3.11+ và elan với toolchain đã ghim. Thay PAPER bằng đường dẫn đầy đủ đến gói phản biện, đặt ngoài thư mục mã.

~python -B scripts/Test-LeanResearchGate.py
~python -B scripts/Verify-LeanResearch.py --jobs 1
~python -B "PAPER/audit.py" .
~python -B scripts/Test-PlaneRecognition.py

Kiểm tra ví dụ hữu tỉ không thay thế chứng minh trên số thực. Muốn kiểm tra bản đã nhận trước khi dựng lại, dùng bảng SHA-256 và chỉ dẫn đi kèm. Cổng nghiên cứu không thay kiểm toán bản Zenodo DR0149-r3.

:AI hỗ trợ phân tích, viết, kiểm tra hình thức và dàn trang. Đây là bản thảo tiếng Việt để phản biện, không phải bản thay thế cho bài [12].

---

# C   Chỉ dẫn Lean: logic và quan sát

Thêm tiền tố Nullivance. vào mỗi tên dưới đây. Đọc các giả thiết trong FoundationProfile.log trước khi áp dụng kết quả. Các chỉ dẫn L là mã tra cứu riêng của bản thảo.

~L01    Continuous.eval_mem
~L02    Continuous.exact_projection
~L03    Continuous.sat_projection
~L04    Continuous.latent_collapse
~L05    Metatheory.derives_iff_consequence4
~L06    Metatheory.derives_iff_consequenceC
~L07    Metatheory.consequenceCAt_iff_consequence4
~L08    Metatheory.compactness_consequenceC_set
~L09    Metatheory.non_explosion
~L10    Metatheory.signs_not_internalizable
~L11    Metatheory.oplus_not_definable
~L12    Metatheory.nd_incomplete
~L13    Metatheory.NDO.complete
~L14    Metatheory.consequence4OnClassical_iff_bool
~L15    FDE.consequence_iff_npl
~L16    FDE.signedConsequence_iff_npl
~L17    Dtau_prime
~L18    Tneg_not_prime
~L19    Fneg_not_prime
~L20    Generative.init_surjective
~L21    Generative.init_flip
~L22    Generative.quasivant_projects_N
~L23    Generative.polar_kills_intensity
~L24    Recognition.recognizable_iff_fiber_constant
~L25    Recognition.every_frame_silent_ambiguity
~L26    Recognition.quasivance_not_recognizable_after_processing
~L27    Recognition.stable_history_no_recognition
~L28    Recognition.passive_impossible_active_possible
~L29    Recognition.activeProbeSignature_injective
~L30    Recognition.sequential_neutralization_erases_structure

:01–04 ngữ nghĩa · 05–13 siêu lý thuyết · 14–19 so sánh · 20–23 tầng sinh · 24–30 nhận biết.

---

# D   Chỉ dẫn Lean: giới hạn và hồ sơ

Cùng quy ước bỏ tiền tố Nullivance. Các tên L52–L60 thuộc tệp bổ sung, không phải khai báo được gán cho bản lưu trữ cũ.

~L31    Recognition.historyForces_iff_exists_known
~L32    Recognition.classifyHistory_complete
~L33    Recognition.stream_zero_clamp_iff_attained
~L34    Recognition.boundary_ready_iff_contact
~L35    Recognition.scanObservedContact_boundary
~L36    Recognition.scanObservedContact_cutoff_sharp
~L37    FiniteFO.qDerivesExtCore_iff_qconsequence4Sig
~L38    FiniteFO.ReplayGroundBoundary.unrestricted_ground_soundness_refuted
~L39    InfiniteFO.formula_projection_counterexample
~L40    InfiniteFO.checkedFiniteOpenEquality_sound
~L41    Recognition.FormulaBox.certifies_iff
~L42    Recognition.ThresholdPatterns.exact_iff_patterns
~L43    Recognition.PatternChecker.run_valid
~L44    Recognition.TableHull.least
~L45    Recognition.JointMeasurements.run_spec
~L46    Recognition.JointAppend.update_rebuild
~L47    Recognition.JointSnapshot.save_inj
~L48    Recognition.JointSnapshot.restore_resume
~L49    Recognition.ArchiveHistory.feasible_collision
~L50    Recognition.ArchiveHistory.no_decoder
~L51    Recognition.ArchiveHistory.accepted_iff
~L52    FoundationsI.profile_eq_iff
~L53    FoundationsI.recover_scalar
~L54    FoundationsI.faithful_iff
~L55    FoundationsI.allCuts
~L56    FoundationsI.rationalCuts
~L57    FoundationsI.passive_iff
~L58    FoundationsI.latent_loss
~L59    FoundationsI.finite_loss
~L60    FoundationsI.complementary_obstruction

:31–36 lịch sử và thời gian · 37–40 lượng từ · 41–51 dữ liệu · 52–60 chứng minh bổ sung.

---

# E   Chỉ dẫn Lean: phép đo và giới hạn

Tên đầy đủ có tiền tố Nullivance. như ở phụ lục C. L66–L84 nằm trong tệp bổ sung FoundationProfile.lean. Nhật ký kèm theo ghi kiểu đầy đủ và các phụ thuộc tiên đề.

## Định lý thư viện được dẫn thêm

~L61    Metatheory.NDO.truthCore_equiv
~L62    Metatheory.truthCore_oplusFree
~L63    Recognition.boxWitnessCandidates_length
~L64    Recognition.ArchiveHistory.byte_spec
~L65    Recognition.ArchiveHistory.history_spec

## Phân loại thụ động, hai can thiệp và sai số

~L66    FoundationsI.silent
~L67    FoundationsI.local_passive
~L68    FoundationsI.probe_eq
~L69    FoundationsI.active_iff
~L70    FoundationsI.full_iff
~L71    FoundationsI.flat_fails
~L72    FoundationsI.folded_read
~L73    FoundationsI.strict_gap
~L74    FoundationsI.noise_iff
~L75    FoundationsI.noisy_fails

## Chiến lược, miền vô hạn và điều kiện đủ

~L76    FoundationsI.pairwise
~L77    FoundationsI.erased
~L78    FoundationsI.preserved
~L79    FoundationsI.init_range
~L80    FoundationsI.local_eval
~L81    FoundationsI.infinite_gap
~L82    FoundationsI.no_simulation
~L83    FoundationsI.side_gap
~L84    FoundationsI.margin_suffices

:L67 chỉ xét hồ sơ có nguồn sinh. L69–L70 dùng phép đo chính xác trên bản sao. L74–L75 và L83–L84 dùng nhiễu thực bị chặn. L76–L78 kiểm tra một hệ hữu hạn cụ thể. L81 không giả định công thức vô hạn.

---

# F   Tài liệu và nguồn đối chiếu

Các mục dưới đây dẫn đến trang gốc hoặc bản toàn văn. Tên số trong ngoặc vuông ở phần nội dung chỉ các mục này. Danh mục chọn lọc nhằm đối chiếu định nghĩa và kết quả, không phải một khảo sát toàn bộ văn liệu.

## Ngữ nghĩa và hệ quả

[1] N. D. Belnap Jr. (1977). A Useful Four-Valued Logic. Trong Modern Uses of Multiple-Valued Logic, tr. 5–37. DOI 10.1007/978-94-010-1161-7_2. | https://doi.org/10.1007/978-94-010-1161-7_2

[2] O. Arieli & A. Avron (1996). Reasoning with logical bilattices. Journal of Logic, Language and Information 5, 25–63. DOI 10.1007/BF00215626. | https://doi.org/10.1007/BF00215626

[3] U. Rivieccio (2010). An Algebraic Study of Bilattice-Based Logics. arXiv:1010.2552. Xem phần về hai thứ tự và bộ lọc kép. | https://arxiv.org/abs/1010.2552

[4] M. Bílková, S. Frittella & D. Kozhemiachenko (2022). Paraconsistent Gödel modal logic. Định nghĩa 4, các mệnh đề về phủ định, hội và tuyển. arXiv:2203.01237. | https://arxiv.org/abs/2203.01237

[5] S. Frittella & D. Kozhemiachenko (2024). Filter-induced entailment relations in paraconsistent Gödel logics. arXiv:2405.18262. | https://arxiv.org/abs/2405.18262

## Quan sát, khả năng biết và thứ tự

[6] A. Baltag & J. van Benthem (2024). Knowability as continuity: a topological account of informational dependence. arXiv:2401.06962. | https://arxiv.org/abs/2401.06962

[7] S. Vickers (1989). Topology via Logic. Cambridge University Press, chương 5, §5.1. | https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/Topology/Vickers1989TopologyViaLogic.pdf#page=63

[8] K. Genin & K. T. Kelly (2017). The Topology of Statistical Verifiability. EPTCS 251, 236–250. DOI 10.4204/EPTCS.251.17. | https://doi.org/10.4204/EPTCS.251.17

[9] A. Balan, A. Kurz & J. Velebil (2015). Positive fragments of coalgebraic logics. LMCS 11(3:18), tr. 20. | https://arxiv.org/pdf/1402.5922#page=20

## Hồ sơ Nullivance · Trinh Tung Lam

[10] T. T. Lam (2026). Nullivance Logic: Foundations, Quantified Reasoning, and Certified Recognition. Zenodo, DR0149-r3. DOI 10.5281/zenodo.24058589. | https://doi.org/10.5281/zenodo.24058589

[11] T. T. Lam. Nullivance Logic. Mã Lean đến mốc DR-0197, GitHub, commit 0fc2734. | https://github.com/lamtung0487-droid/nullivance-logic/tree/0fc2734159f0e3219fc9e3179788e9a2ab45ea1c

[12] T. T. Lam (2026). Nullivance Logic: Exact Threshold Certificates and the Limits of Measurement Summaries. alphaXiv:2612.nullivance-logic-threshold-certificates. | https://www.alphaxiv.org/abs/2612.nullivance-logic-threshold-certificates

:[10–12] là các phiên bản trước của chính dự án. Khi kiểm tra phát biểu trong chuyên khảo này, dùng mã tại [20] và các tệp bổ sung ở Phụ lục B.

---

# G   Lát cắt, quan sát và phạm vi đóng góp

## Định lý 5 so với phân rã tập mờ

Đặt miền U gồm các cặp (nguyên tử, phía) và đặt μ(p, thuận) = t(p), μ(p, nghịch) = f(p). Toàn bộ bit của các nguyên tử ở ngưỡng r chính là tập các u thỏa μ(u) ≥ r. Theo Bổ đề 4, hồ sơ công thức và họ lát cắt này xác định lẫn nhau.

Nếu D thỏa Định lý 5, với mỗi x = μ(u) ta có x = sup({0} hợp {r thuộc D : 0 < r ≤ x}). Thật vậy, x chặn trên; nếu 0 ≤ y < x thì có r trong (y,x]. Đây là cách viết lại nguyên lý tái dựng vô hướng. Trường hợp hữu tỉ có trong [13, (10)]. Điều kiện (ii) trên phần hợp lệ của D là tính trù mật từ dưới trong [14, Định nghĩa 1]. Định lý 3 của [14] phát biểu cho một dãy trù mật từ trên; chứng minh dùng tính trù mật từ dưới. Không đồng nhất các giả thiết này.

[13] H.-C. Wu (2013). Decomposition and construction of fuzzy sets and their applications to the arithmetic operations on fuzzy quantities. Fuzzy Sets and Systems 233, 1–25. DOI 10.1016/j.fss.2013.04.014. | https://doi.org/10.1016/j.fss.2013.04.014

[14] W. Wang & Z. Wang (2014). Total orderings defined on the set of all fuzzy numbers. Fuzzy Sets and Systems 243, 131–141. DOI 10.1016/j.fss.2013.09.005. | https://doi.org/10.1016/j.fss.2013.09.005

## Phân biệt trạng thái bằng thí nghiệm

[15] E. D. Sontag (1998). Mathematical Control Theory: Deterministic Finite Dimensional Systems, ấn bản 2, §6.1, đặc biệt Ví dụ 6.1.7; §6.8 về hiện thực hóa. | https://sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf#page=277

[16] R. M. Hierons, G.-V. Jourdan, H. Ural & H. Yenigün (2008). Using Adaptive Distinguishing Sequences in Checking Sequence Constructions. SAC, 682–687. DOI 10.1145/1363686.1363850. | https://doi.org/10.1145/1363686.1363850

**Phạm vi đóng góp.** So với [12], chuyên khảo tập trung vào việc xác định Q, các phép can thiệp, điều kiện chịu nhiễu và ngân sách đo trên một mẫu. Các kết quả hai mẫu bit và đối chiếu tệp đã được trình bày ở [12]. Không nhận quyền ưu tiên cho FOUR, nguyên lý lát cắt hay phép thử từng cặp.

:Đối chiếu văn liệu và công thức sup trên trang này là lập luận toán học trên giấy. Lean kiểm tra tiêu chuẩn đơn ánh và các trường hợp cụ thể ở §§10–11.

---

# H   Từ cây thí nghiệm tới động lực

## Chỉ mục bổ sung đến DR-0201

Tiền tố: Nullivance.Recognition.Destructive. Tên đầy đủ và kiểu định lý có trong DynamicIndex.log. M01–03: §21. M04–06: §22. M07–09: §23. M10–40: §§24–28.

~M01    Alpha.exact_budget
~M02    Alpha.no_fixed
~M03    Alpha.unrestricted
~M04    Cross.exact_budget
~M05    Cross.minimum
~M06    Cross.no_fixed
~M07    Coupled.exact_budget
~M08    Coupled.strong_iff
~M09    Coupled.no_fixed
~M10    Plane.target_iff
~M11    Plane.plane_bijective
~M12    Plane.exact_budget
~M13    Plane.cutoff
~M14    Plane.clean_possible
~M15    Plane.strong_iff
~M16    Plane.check_spec
~M17    Plane.mixed_inj
~M18    Plane.square
~M19    Plane.sufficient
~M20    Plane.required
~M21    Plane.strong_required
~M22    Plane.demo_exact
~M23    Plane.demo_not_full
~M24    Plane.strong_sufficient
~M25    Plane.embed_inj
~M26    Plane.gain_strict
~M27    Plane.low_path
~M28    Plane.high_path
~M29    Plane.stuck
~M30    Plane.tracks_step
~M31    Plane.read_ok
~M32    Plane.necessary
~M33    Plane.strategy_ok
~M34    Plane.label_intact
~M35    Plane.early
~M36    Plane.mixed_label
~M37    Plane.outer_step
~M38    Plane.inner_step
~M39    Plane.floor_growth
~M40    Plane.before

---

# I   Nhận biết trong số lượt đo hữu hạn

## Một lập luận trên giấy cho mô hình trộn (§28)

Cố định các tham số hữu tỉ, kể cả trọng số trộn. Sau lịch sử h, xét mọi cặp (điểm đầu, điểm hiện tại) phù hợp với h. U(h) nghĩa là không có hai cặp khác nhãn đầu. Với nhận biết thông thường, đặt R(h) luôn đúng. Nếu phải giữ điểm gốc, R(h) loại trường hợp hai điểm đầu khác nhau cùng dẫn đến một điểm hiện tại.

~W(0,h) = R(h) ∧ U(h).
~W(d+1,h) = R(h) ∧ (U(h) ∨ (tồn tại cổng q, mọi y: W(d,hqy))).

W(d,h) nghĩa là có thể thắng với d lượt còn lại. Quy nạp theo d. Khi nhãn chưa thống nhất, phải chọn cổng trước khi biết phản hồi y. Sau mỗi y, chọn một cây con thắng; ghép các cây đó cho chiều ngược lại. R được kiểm cả sau lần chuyển cuối. Với lịch sử bất khả thi, cả U và R đúng theo quy ước lượng từ, không cấp chứng nhận tri thức.

Tách từng phép lấy cực tiểu thành hai trường hợp và lượng hóa các trạng thái trung gian. Tại gốc ta được một câu đóng trong số học tuyến tính thực [24]. Đây không phải thuật toán Lean hay cận dừng chung. Đối chiếu [21, §3.1] về nhãn trong mô hình tất định, [22] về che giấu trạng thái đầu và [23] về phân biệt dưới nhiễu bị chặn.

## Tài liệu và mã nguồn cho §§19–28

[17] P. van den Bos & F. Vaandrager. State Identification for Labeled Transition Systems with Inputs and Outputs (2019). arXiv:1907.11034. | https://arxiv.org/abs/1907.11034

[18] X. Ni, M. Ornik, G. Chou & S. Coogan. Safe, Real-Time Active Model Discrimination and Fault Diagnosis for Nonlinear Systems via Differentiable Reachability (2026). arXiv:2606.19590. | https://arxiv.org/abs/2606.19590

[19] A. Achilleos & V. Kyriakou. A Topological Framework for Finite Behavioural Observations and Verification (2026). arXiv:2606.23975. | https://arxiv.org/abs/2606.23975

[20] T. T. Lam. Nullivance Logic. Mã Lean và cổng kiểm tra đến DR-0201, GitHub, commit 55bc550. | https://github.com/lamtung0487-droid/nullivance-logic/tree/55bc55003e7e7aa652fbe6ceb21f2c67f5b55e1a

[21] L. Zhang & C. Xu (2026). Certified Task-Conditioned Active Observability, §3.1. arXiv:2609.28520. | https://arxiv.org/abs/2609.28520

[22] A. Saboori & C. N. Hadjicostis (2013). Verification of initial-state opacity in security applications of discrete event systems. Information Sciences 246, 115–132. DOI 10.1016/j.ins.2013.05.033. | https://doi.org/10.1016/j.ins.2013.05.033

[23] J. K. Scott, R. Findeisen, R. D. Braatz & D. M. Raimondo (2014). Input design for guaranteed fault diagnosis using zonotopes. Automatica 50(6), 1580–1589. DOI 10.1016/j.automatica.2014.03.016. | https://doi.org/10.1016/j.automatica.2014.03.016

[24] D. Monniaux (2008). A Quantifier Elimination Algorithm for Linear Real Arithmetic. arXiv:0803.1575. | https://arxiv.org/abs/0803.1575
