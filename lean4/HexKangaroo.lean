/-
  Cephe 1 — Hedef 3: Lean 4.36.0 Resmi İspatları
  2D Altıgen-Eisenstein mu_6-Kangaroo, Saf-Wild 60° Birim-Norm Çarpışma Teoremi,
  Z[ω] Altıgen Kovaryans Alanı ve GLV 1D Faz Geçişi Alt-Kritik Sıfır-Sarım Teoremi.

  Özellikler:
  - 0 sorry, 0 admit, 0 native_decide, 0 özel aksiyom (tamamen saf Lean 4.36.0 çekirdeği)
  - 22 kamusal teorem
-/

namespace HexKangaroo

/-- Eisenstein tam sayısı `z = a + b * ω`, burada `ω² + ω + 1 = 0` (`ω² = -1 - ω`). -/
@[ext]
structure Eisenstein where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Eisenstein

def zero : Eisenstein := ⟨0, 0⟩
def one : Eisenstein := ⟨1, 0⟩
def omega : Eisenstein := ⟨0, 1⟩
/-- `ω² = -1 - ω` -/
def omega2 : Eisenstein := ⟨-1, -1⟩
/-- İlkel 6. birim kökü `ζ₆ = -ω² = 1 + ω` (60° dönme). -/
def zeta6 : Eisenstein := ⟨1, 1⟩
/-- `ζ₆⁻¹ = -ω` (-60° dönme). -/
def zeta6Inv : Eisenstein := ⟨0, -1⟩

def add (x y : Eisenstein) : Eisenstein := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Eisenstein) : Eisenstein := ⟨-x.a, -x.b⟩
def sub (x y : Eisenstein) : Eisenstein := ⟨x.a - y.a, x.b - y.b⟩

/--
  `(a + bω)(c + dω) = ac + (ad + bc)ω + bdω²
                    = (ac - bd) + (ad + bc - bd)ω`
  çünkü `ω² = -1 - ω`.
-/
def mul (x y : Eisenstein) : Eisenstein :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Karmaşık eşlenik: `conj (a + bω) = a + bω² = (a - b) - bω`. -/
def conj (x : Eisenstein) : Eisenstein :=
  ⟨x.a - x.b, -x.b⟩

/-- Eisenstein cebirsel normu: `N(a + bω) = a² - ab + b²`. -/
def norm (x : Eisenstein) : Int :=
  x.a * x.a - x.a * x.b + x.b * x.b

/-- Düzgün altıgen (Eisenstein) yarıçap koşulu: `max(|a|, |b|, |a - b|) ≤ L`. -/
def inHex (L : Int) (x : Eisenstein) : Prop :=
  -L ≤ x.a ∧ x.a ≤ L ∧ -L ≤ x.b ∧ x.b ≤ L ∧ -L ≤ x.a - x.b ∧ x.a - x.b ≤ L

/-- Altıgen kabuk / norm-topu tam nokta sayısı `W(L) = 3L² + 3L + 1`. -/
def hexCount (L : Int) : Int :=
  3 * L * L + 3 * L + 1

instance : Zero Eisenstein := ⟨zero⟩
instance : One Eisenstein := ⟨one⟩
instance : Add Eisenstein := ⟨add⟩
instance : Neg Eisenstein := ⟨neg⟩
instance : Sub Eisenstein := ⟨sub⟩
instance : Mul Eisenstein := ⟨mul⟩

@[simp] theorem zero_a : (0 : Eisenstein).a = 0 := rfl
@[simp] theorem zero_b : (0 : Eisenstein).b = 0 := rfl
@[simp] theorem one_a : (1 : Eisenstein).a = 1 := rfl
@[simp] theorem one_b : (1 : Eisenstein).b = 0 := rfl
@[simp] theorem add_a (x y : Eisenstein) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Eisenstein) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : Eisenstein) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Eisenstein) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : Eisenstein) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : Eisenstein) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : Eisenstein) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] theorem mul_b (x y : Eisenstein) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

/-- Yardımcı: Her tam sayının karesi negatif değildir. -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : 0 ≤ (-x) * (-x) := Int.mul_nonneg h2 h2
    have h4 : (-x) * (-x) = x * x := by grind
    omega

/-- Yardımcı: `0 ≤ u ≤ v` ise `u * u ≤ v * v`. -/
private theorem int_sq_le_sq_nonneg {u v : Int} (hu : 0 ≤ u) (huv : u ≤ v) : u * u ≤ v * v := by
  have h1 : 0 ≤ v - u := by omega
  have h2 : 0 ≤ v + u := by omega
  have h3 : 0 ≤ (v - u) * (v + u) := Int.mul_nonneg h1 h2
  have h4 : (v - u) * (v + u) = v * v - u * u := by grind
  omega

/-- Yardımcı: `-v ≤ u ≤ v` ise `u * u ≤ v * v`. -/
private theorem int_abs_le_sq_le {u v : Int} (hlo : -v ≤ u) (hhi : u ≤ v) : u * u ≤ v * v := by
  by_cases hu : 0 ≤ u
  · exact int_sq_le_sq_nonneg hu hhi
  · have h1 : 0 ≤ -u := by omega
    have h2 : -u ≤ v := by omega
    have h3 := int_sq_le_sq_nonneg h1 h2
    have h4 : (-u) * (-u) = u * u := by grind
    omega

/-- Yardımcı: `u * u ≤ 1` ise `u = -1 ∨ u = 0 ∨ u = 1`. -/
private theorem int_sq_le_one {u : Int} (h : u * u ≤ 1) : u = -1 ∨ u = 0 ∨ u = 1 := by
  by_cases h1 : 2 ≤ u
  · have := int_sq_le_sq_nonneg (by omega : (0 : Int) ≤ 2) h1
    omega
  · by_cases h2 : u ≤ -2
    · have := int_sq_le_sq_nonneg (by omega : (0 : Int) ≤ 2) (by omega : 2 ≤ -u)
      have hsq : (-u) * (-u) = u * u := by grind
      omega
    · omega

/-- Yardımcı: `u * u = 4` ise `u = -2 ∨ u = 2`. -/
private theorem int_sq_eq_four {u : Int} (h : u * u = 4) : u = -2 ∨ u = 2 := by
  by_cases h1 : 3 ≤ u
  · have := int_sq_le_sq_nonneg (by omega : (0 : Int) ≤ 3) h1
    omega
  · by_cases h2 : u ≤ -3
    · have := int_sq_le_sq_nonneg (by omega : (0 : Int) ≤ 3) (by omega : 3 ≤ -u)
      have hsq : (-u) * (-u) = u * u := by grind
      omega
    · have : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1 ∨ u = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

/-- `μ₆` birim grubu indeksi:
    0 -> 1, 1 -> -ω, 2 -> ω², 3 -> -1, 4 -> ω, 5 -> -ω² (= ζ₆). -/
def mu6Unit : Fin 6 → Eisenstein
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨0, -1⟩
  | ⟨2, _⟩ => ⟨-1, -1⟩
  | ⟨3, _⟩ => ⟨-1, 0⟩
  | ⟨4, _⟩ => ⟨0, 1⟩
  | ⟨5, _⟩ => ⟨1, 1⟩

/-- `μ₆` çarpım tablosu: `mu6Unit i * mu6Unit j = mu6Unit ((i + j) mod 6)`. -/
def mu6MulIdx (i j : Fin 6) : Fin 6 :=
  ⟨(i.val + j.val) % 6, Nat.mod_lt _ (by decide)⟩

def mu6InvIdx (i : Fin 6) : Fin 6 :=
  ⟨(6 - i.val) % 6, Nat.mod_lt _ (by decide)⟩

/- ============================================================================
   BÖLÜM 1: EİSENSTEİN HALKASI VE μ₆ BİRİM GRUBU TEOREMLERİ
   ============================================================================ -/

/-- Teorem 1: `ω` minimal polinomu: `ω² + ω + 1 = 0`. -/
theorem omega_minimal_poly : omega * omega + omega + 1 = 0 := by
  decide

/-- Teorem 2: `ω³ = 1`. -/
theorem omega_cube : omega * omega * omega = 1 := by
  decide

/-- Teorem 3: `ζ₆ = 1 + ω = -ω²` ilkel 6. birim köküdür: `ζ₆² - ζ₆ + 1 = 0`, `ζ₆³ = -1`, `ζ₆⁶ = 1`. -/
theorem zeta6_identities :
    zeta6 * zeta6 - zeta6 + 1 = 0 ∧
    zeta6 * zeta6 * zeta6 = -1 ∧
    zeta6 * zeta6 * zeta6 * zeta6 * zeta6 * zeta6 = 1 ∧
    zeta6 * zeta6Inv = 1 := by
  decide

/-- Teorem 4: Eisenstein çarpımı değişmelidir. -/
theorem mul_comm (x y : Eisenstein) : x * y = y * x := by
  apply Eisenstein.ext <;> simp only [mul_a, mul_b] <;> grind

/-- Teorem 5: Eisenstein çarpımı birleşmelidir. -/
theorem mul_assoc (x y z : Eisenstein) : (x * y) * z = x * (y * z) := by
  apply Eisenstein.ext <;> simp only [mul_a, mul_b] <;> grind

/-- Teorem 6: Eisenstein çarpımı toplama ve çıkarma üzerine dağılır. -/
theorem mul_add_sub (x y z : Eisenstein) :
    x * (y + z) = x * y + x * z ∧ x * (y - z) = x * y - x * z := by
  constructor <;> apply Eisenstein.ext <;> simp only [mul_a, mul_b, add_a, add_b, sub_a, sub_b] <;> grind

/-- Teorem 7: Norm çarpımsaldır: `N(x * y) = N(x) * N(y)`. -/
theorem norm_mul (x y : Eisenstein) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b]
  grind

/-- Teorem 8: Eşlenik ve norm özdeşliği: `x * conj x = ⟨N(x), 0⟩` ve `N(conj x) = N(x)`. -/
theorem mul_conj_and_norm_conj (x : Eisenstein) :
    x * conj x = ⟨norm x, 0⟩ ∧ norm (conj x) = norm x := by
  constructor
  · apply Eisenstein.ext <;> simp only [mul_a, mul_b, conj, norm] <;> grind
  · simp only [conj, norm]; grind

/-- Teorem 9: Pozitif belirlilik: `4 * N(x) = (2a - b)² + 3b²`, dolayısıyla `N(x) ≥ 0` ve `N(x) = 0 ↔ x = 0`. -/
theorem norm_nonneg_and_zero_iff (x : Eisenstein) :
    4 * norm x = (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b) ∧
    0 ≤ norm x ∧
    (norm x = 0 ↔ x = 0) := by
  cases x with | mk a b =>
  have h4 : 4 * norm ⟨a, b⟩ = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by
    simp only [norm]; grind
  have hsq1 : 0 ≤ (2 * a - b) * (2 * a - b) := int_sq_nonneg (2 * a - b)
  have hsq2 : 0 ≤ b * b := int_sq_nonneg b
  have hnn : 0 ≤ norm ⟨a, b⟩ := by omega
  refine ⟨h4, hnn, ?_⟩
  constructor
  · intro hz
    have hb0 : b * b = 0 := by omega
    have hb : b = 0 := by
      rcases Int.mul_eq_zero.mp hb0 with h | h <;> exact h
    have ha0 : (2 * a - b) * (2 * a - b) = 0 := by omega
    have ha2 : 2 * a - b = 0 := by
      rcases Int.mul_eq_zero.mp ha0 with h | h <;> exact h
    have ha : a = 0 := by omega
    apply Eisenstein.ext <;> simp only [zero_a, zero_b] <;> omega
  · intro hz
    rw [hz]; decide

/-- Teorem 10: Tüm 6 `μ₆` biriminin (`1, -ω, ω², -1, ω, -ω²`) normu kesinlikle `1`'dir. -/
theorem mu6_units_norm_one : ∀ i : Fin 6, norm (mu6Unit i) = 1 := by
  decide

/-- Teorem 11: `μ₆` çarpım ve ters alma altında kapalı 6-elemanlı gruptur (`mu6Unit i * mu6Unit j = mu6Unit (i+j)`). -/
theorem mu6_group_laws :
    (∀ i j : Fin 6, mu6Unit i * mu6Unit j = mu6Unit (mu6MulIdx i j)) ∧
    (∀ i : Fin 6, mu6Unit i * mu6Unit (mu6InvIdx i) = 1) ∧
    (∀ i j : Fin 6, mu6Unit i = mu6Unit j → i = j) := by
  decide

/-- Teorem 12 (Tam Karakterizasyon): `N(x) = 1 ↔ ∃ i : Fin 6, x = mu6Unit i`. -/
theorem norm_one_iff_mu6 (x : Eisenstein) :
    norm x = 1 ↔ ∃ i : Fin 6, x = mu6Unit i := by
  constructor
  · intro hn
    cases x with | mk a b =>
    have h4 : 4 * norm ⟨a, b⟩ = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by
      simp only [norm]; grind
    have hsq1 : 0 ≤ (2 * a - b) * (2 * a - b) := int_sq_nonneg (2 * a - b)
    have hbb : b * b ≤ 1 := by omega
    rcases int_sq_le_one hbb with rfl | rfl | rfl
    · have hsq : (2 * a + 1) * (2 * a + 1) ≤ 1 := by grind
      rcases int_sq_le_one hsq with h | h | h
      · exact ⟨⟨2, by decide⟩, by apply Eisenstein.ext <;> simp only [mu6Unit] <;> omega⟩
      · omega
      · exact ⟨⟨1, by decide⟩, by apply Eisenstein.ext <;> simp only [mu6Unit] <;> omega⟩
    · have hsq : (2 * a) * (2 * a) = 4 := by grind
      rcases int_sq_eq_four hsq with h | h
      · exact ⟨⟨3, by decide⟩, by apply Eisenstein.ext <;> simp only [mu6Unit] <;> omega⟩
      · exact ⟨⟨0, by decide⟩, by apply Eisenstein.ext <;> simp only [mu6Unit] <;> omega⟩
    · have hsq : (2 * a - 1) * (2 * a - 1) ≤ 1 := by grind
      rcases int_sq_le_one hsq with h | h | h
      · exact ⟨⟨4, by decide⟩, by apply Eisenstein.ext <;> simp only [mu6Unit] <;> omega⟩
      · omega
      · exact ⟨⟨5, by decide⟩, by apply Eisenstein.ext <;> simp only [mu6Unit] <;> omega⟩
  · rintro ⟨i, rfl⟩
    exact mu6_units_norm_one i

/- ============================================================================
   BÖLÜM 2: SAF-WILD 60° ÇARPIŞMA TEOREMİ VE SIFIR NORM ŞİŞMESİ
   ============================================================================ -/

/-- Teorem 13 (Saf-Wild 60° Birim-Norm Teoremi):
    `N(1 - ζ₆) = 1`, `N(1 - ζ₆⁻¹) = 1` (birim norm!),
    `N(1 - ω) = 3`, `N(1 - ω²) = 3`, `N(1 - (-1)) = 4`. -/
theorem pure_wild_60deg_unit_norms :
    norm (1 - zeta6) = 1 ∧
    norm (1 - zeta6Inv) = 1 ∧
    norm (1 - omega) = 3 ∧
    norm (1 - omega2) = 3 ∧
    norm (1 - (-1 : Eisenstein)) = 4 := by
  decide

/-- Teorem 14 (Tüm `u ≠ v ∈ μ₆` Çiftleri İçin Norm Spektrumu):
    Herhangi iki farklı `μ₆` biriminin farkının normu yalnızca `{1, 3, 4}` kümesindedir;
    ve tam olarak 60° farkında (`u / v = ζ₆^{±1}`) norm `1`'dir (sıfır norm şişmesi!). -/
theorem mu6_diff_norm_spectrum :
    (∀ i j : Fin 6, i ≠ j →
      let d := norm (mu6Unit i - mu6Unit j)
      d = 1 ∨ d = 3 ∨ d = 4) ∧
    (∀ i j : Fin 6,
      norm (mu6Unit i - mu6Unit j) = 1 ↔
      ((i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val)) := by
  decide

/-- Teorem 15 (Sıfır Norm Şişmesiyle Kesin 60° Saf-Wild Anahtar Geri Çözümü):
    İki Wild yürüyüşü 60° çarpıştığında `k + d₁ = ζ₆ * (k + d₂)` ise,
    `1 - ζ₆ = -ω ∈ μ₆` terslenebilir bir birim olduğundan (`(1 - ζ₆)⁻¹ = ζ₆ ∈ Z[ω]`),
    gizli anahtar `k` hiçbir bölme/norm şişmesi olmadan doğrudan `Z[ω]` içinde
    `k = ζ₆ * (ζ₆ * d₂ - d₁)` şeklinde kesin geri çözülür ve `N((1 - ζ₆) * k) = N(k)`! -/
theorem pure_wild_60deg_exact_recovery (k d1 d2 : Eisenstein)
    (hcoll : k + d1 = zeta6 * (k + d2)) :
    k = zeta6 * (zeta6 * d2 - d1) ∧
    norm ((1 - zeta6) * k) = norm k := by
  have h1 : norm ((1 - zeta6) * k) = norm k := by
    rw [norm_mul]
    have hunit : norm (1 - zeta6) = 1 := by decide
    rw [hunit]; omega
  refine ⟨?_, h1⟩
  have ha := congrArg Eisenstein.a hcoll
  have hb := congrArg Eisenstein.b hcoll
  simp only [add_a, add_b, mul_a, mul_b, zeta6] at ha hb
  apply Eisenstein.ext <;> simp only [mul_a, mul_b, sub_a, sub_b, zeta6] <;> omega

/-- Teorem 16 (Genel `u ≠ v ∈ μ₆` Çarpışma Denklemi):
    `u * (k + d₁) = v * (k + d₂)` ise `(u - v) * k = v * d₂ - u * d₁`
    ve `N((u - v) * k) = N(u - v) * N(k)`. -/
theorem general_mu6_collision_equation (i j : Fin 6) (k d1 d2 : Eisenstein)
    (hcoll : mu6Unit i * (k + d1) = mu6Unit j * (k + d2)) :
    (mu6Unit i - mu6Unit j) * k = mu6Unit j * d2 - mu6Unit i * d1 ∧
    norm ((mu6Unit i - mu6Unit j) * k) = norm (mu6Unit i - mu6Unit j) * norm k := by
  refine ⟨?_, norm_mul _ _⟩
  have ha := congrArg Eisenstein.a hcoll
  have hb := congrArg Eisenstein.b hcoll
  simp only [add_a, add_b, mul_a, mul_b] at ha hb
  apply Eisenstein.ext <;> simp only [mul_a, mul_b, sub_a, sub_b] <;> grind

/- ============================================================================
   BÖLÜM 3: ALTIĞEN TOPU μ₆-İNVARYANSI, KOVARYANS ALANI VE YÖRÜNGE KÜÇÜLMESİ
   ============================================================================ -/

/-- Teorem 17 (Altıgen Norm Topunun `μ₆`-İnvaryansı):
    Her `u ∈ μ₆` birimi için `z ∈ H_L ↔ u * z ∈ H_L`!
    (Dikdörtgen `[-L, L]²`'nin aksine Eisenstein altıgeni `H_L` tam `μ₆`-simetriktir.) -/
theorem hex_ball_mu6_invariant (L : Int) (z : Eisenstein) (i : Fin 6) :
    inHex L (mu6Unit i * z) ↔ inHex L z := by
  rcases i with ⟨idx, hidx⟩
  match idx, hidx with
  | 0, _ => simp only [inHex, mu6Unit, mul_a, mul_b]; constructor <;> intro h <;> omega
  | 1, _ => simp only [inHex, mu6Unit, mul_a, mul_b]; constructor <;> intro h <;> omega
  | 2, _ => simp only [inHex, mu6Unit, mul_a, mul_b]; constructor <;> intro h <;> omega
  | 3, _ => simp only [inHex, mu6Unit, mul_a, mul_b]; constructor <;> intro h <;> omega
  | 4, _ => simp only [inHex, mu6Unit, mul_a, mul_b]; constructor <;> intro h <;> omega
  | 5, _ => simp only [inHex, mu6Unit, mul_a, mul_b]; constructor <;> intro h <;> omega

/-- Teorem 18 (Altıgen Kabuk Sayımı ve 6-Bölünebilirlik):
    `W(0) = 1`, `W(L + 1) - W(L) = 6 * (L + 1)` ve `W(L) - 1 = 3 * L * (L + 1)`
    (her kabuk `|μ₆| = 6`'nın tam katıdır). -/
theorem hex_shell_count (L : Int) :
    hexCount 0 = 1 ∧
    hexCount (L + 1) - hexCount L = 6 * (L + 1) ∧
    hexCount L - 1 = 3 * L * (L + 1) := by
  simp only [hexCount]
  grind

/-- Teorem 19 (Eisenstein Kafesi Gram Determinantı ve Altıgen-Norm Sandviç Eşitsizliği):
    `(1, ω)` tabanının 2-ölçekli Gram matrisi `G = [[2, -1], [-1, 2]]` olup
    `det(G) = 3`, yani gerçek kovaryans alanı karesi `det(G)/4 = 3/4 = (√3/2)² < 1`!
    Ayrıca `H_L` içindeki her `z` için `N(z) ≤ L²`, ve sınırındaki her `z` için `3L² ≤ 4 N(z)`. -/
theorem eisenstein_covolume_and_hex_norm_sandwich (a b L : Int)
    (ha : -L ≤ a ∧ a ≤ L) (hb : -L ≤ b ∧ b ≤ L) (hab : -L ≤ a - b ∧ a - b ≤ L) :
    (2 * 2 - (-1) * (-1) : Int) = 3 ∧
    norm ⟨a, b⟩ ≤ L * L ∧
    (a = L ∨ a = -L ∨ b = L ∨ b = -L ∨ a - b = L ∨ a - b = -L → 3 * (L * L) ≤ 4 * norm ⟨a, b⟩) := by
  refine ⟨by decide, ?_, ?_⟩
  · simp only [norm]
    have ha2 : a * a ≤ L * L := int_abs_le_sq_le ha.1 ha.2
    have hb2 : b * b ≤ L * L := int_abs_le_sq_le hb.1 hb.2
    have hab2 : (a - b) * (a - b) ≤ L * L := int_abs_le_sq_le hab.1 hab.2
    by_cases hsign : 0 ≤ a * b
    · by_cases ha_eq0 : a = 0
      · subst ha_eq0; grind
      · by_cases ha0 : 0 ≤ a
        · have hb0 : 0 ≤ b := by
            by_cases hbneg : b < 0
            · have : 0 < a * (-b) := Int.mul_pos (by omega) (by omega)
              have : a * (-b) = -(a * b) := by grind
              omega
            · omega
          by_cases hle : a ≤ b
          · have h1 : 0 ≤ a * (b - a) := Int.mul_nonneg ha0 (by omega)
            have h2 : a * a - a * b + b * b = b * b - a * (b - a) := by grind
            omega
          · have h1 : 0 ≤ b * (a - b) := Int.mul_nonneg hb0 (by omega)
            have h2 : a * a - a * b + b * b = a * a - b * (a - b) := by grind
            omega
        · have hb0 : b ≤ 0 := by
            by_cases hbpos : 0 < b
            · have : 0 < (-a) * b := Int.mul_pos (by omega) hbpos
              have : (-a) * b = -(a * b) := by grind
              omega
            · omega
          by_cases hle : b ≤ a
          · have h1 : 0 ≤ (-a) * (a - b) := Int.mul_nonneg (by omega) (by omega)
            have h2 : a * a - a * b + b * b = b * b - (-a) * (a - b) := by grind
            omega
          · have h1 : 0 ≤ (-b) * (b - a) := Int.mul_nonneg (by omega) (by omega)
            have h2 : a * a - a * b + b * b = a * a - (-b) * (b - a) := by grind
            omega
    · have h2 : a * a - a * b + b * b = (a - b) * (a - b) + a * b := by grind
      omega
  · intro hbd
    simp only [norm]
    have h4a : 4 * (a * a - a * b + b * b) = (2 * b - a) * (2 * b - a) + 3 * (a * a) := by grind
    have h4b : 4 * (a * a - a * b + b * b) = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by grind
    have h4c : 4 * (a * a - a * b + b * b) = (a + b) * (a + b) + 3 * ((a - b) * (a - b)) := by grind
    have s1 := int_sq_nonneg (2 * b - a)
    have s2 := int_sq_nonneg (2 * a - b)
    have s3 := int_sq_nonneg (a + b)
    rcases hbd with rfl | h | rfl | h | h | h
    · omega
    · have hsq : a * a = L * L := by rw [h]; grind
      omega
    · omega
    · have hsq : b * b = L * L := by rw [h]; grind
      omega
    · have hsq : (a - b) * (a - b) = L * L := by rw [h]
      omega
    · have hsq : (a - b) * (a - b) = L * L := by rw [h]; grind
      omega

/-- Teorem 20 (`μ₆`-Eşvaryant Yürüyüş Kilitleme Teoremi):
    Herhangi bir `μ₆`-eylemi `act : Fin 6 → α → α` ve `μ₆`-eşvaryant adım fonksiyonu
    `F (act u x) = act u (F x)` için, tüm `t ∈ ℕ` adımlarında `F^[t] (act u x) = act u (F^[t] x)`! -/
def iter {α : Type} (F : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => F (iter F n x)

theorem equivariant_walk_lockstep {α : Type} (act : Fin 6 → α → α) (F : α → α)
    (heq : ∀ u x, F (act u x) = act u (F x)) :
    ∀ t u x, iter F t (act u x) = act u (iter F t x) := by
  intro t
  induction t with
  | zero => intro u x; rfl
  | succ n ih =>
    intro u x
    dsimp [iter]
    rw [ih u x, heq u (iter F n x)]

/-- Teorem 21 (Yörünge Boyutunun 6-Kat Küçülmesi):
    `z ≠ 0` için `u ↦ u * z` (`Fin 6 → Eisenstein`) birebirdir; yani her sıfırdan farklı
    Eisenstein noktasının `μ₆`-yörüngesi tam 6 farklı eleman içerir (`|O(z)| = 6`). -/
theorem mu6_orbit_injective_nonzero (z : Eisenstein) (hz : z ≠ 0) :
    ∀ i j : Fin 6, mu6Unit i * z = mu6Unit j * z → i = j := by
  intro i j hij
  have hdiff : (mu6Unit i - mu6Unit j) * z = 0 := by
    have ha := congrArg Eisenstein.a hij
    have hb := congrArg Eisenstein.b hij
    simp only [mul_a, mul_b] at ha hb
    apply Eisenstein.ext <;> simp only [mul_a, mul_b, sub_a, sub_b, zero_a, zero_b] <;> grind
  have hn0 : norm ((mu6Unit i - mu6Unit j) * z) = 0 := by
    rw [hdiff]; decide
  rw [norm_mul] at hn0
  have hnz : norm z ≠ 0 := by
    intro h
    exact hz ((norm_nonneg_and_zero_iff z).2.2.mp h)
  have hnd : norm (mu6Unit i - mu6Unit j) = 0 := by
    rcases Int.mul_eq_zero.mp hn0 with h | h
    · exact h
    · exact absurd h hnz
  have hsub0 : mu6Unit i - mu6Unit j = 0 := (norm_nonneg_and_zero_iff _).2.2.mp hnd
  have heq_u : mu6Unit i = mu6Unit j := by
    have ha := congrArg Eisenstein.a hsub0
    have hb := congrArg Eisenstein.b hsub0
    simp only [sub_a, sub_b, zero_a, zero_b] at ha hb
    apply Eisenstein.ext <;> omega
  exact mu6_group_laws.2.2 i j heq_u

/-- Teorem 22 (1D Aralık Alt-Kritik GLV Sıfır-Sarım Teoremi):
    GLV kafesi `Λ` içinde sıfırdan farklı her `(a, b) ∈ Λ` vektörü `max(|a|, |b|) ≥ W_c`
    sağlıyorsa, `W < W_c` için `0 ≤ k₁, k₂ ≤ W` ve `(k₁, -k₂) ∈ Λ` (`k₁ ≡ λk₂ mod n`)
    koşulu ZORUNLU OLARAK `k₁ = 0 ∧ k₂ = 0` verir (Faz I: kesin sıfır `μ₆ \ μ₂` çarpışması!). -/
theorem glv_subcritical_no_nontrivial_wrap
    (inLattice : Int → Int → Prop)
    (Wc W : Int)
    (hmin : ∀ a b, inLattice a b → (a ≠ 0 ∨ b ≠ 0) → Wc ≤ a ∨ Wc ≤ -a ∨ Wc ≤ b ∨ Wc ≤ -b)
    (hsub : W < Wc)
    (k1 k2 : Int)
    (hk1 : 0 ≤ k1 ∧ k1 ≤ W)
    (hk2 : 0 ≤ k2 ∧ k2 ≤ W)
    (hlat : inLattice k1 (-k2)) :
    k1 = 0 ∧ k2 = 0 := by
  by_cases h1 : k1 = 0
  · by_cases h2 : k2 = 0
    · exact ⟨h1, h2⟩
    · have hbd := hmin k1 (-k2) hlat (Or.inr (by omega))
      omega
  · have hbd := hmin k1 (-k2) hlat (Or.inl h1)
    omega

end Eisenstein
end HexKangaroo

-- Çekirdek aksiyom denetimi (yalnızca standart Lean aksiyomları, 0 sorryAx, 0 özel aksiyom!):
#print axioms HexKangaroo.Eisenstein.omega_minimal_poly
#print axioms HexKangaroo.Eisenstein.mu6_units_norm_one
#print axioms HexKangaroo.Eisenstein.norm_one_iff_mu6
#print axioms HexKangaroo.Eisenstein.pure_wild_60deg_unit_norms
#print axioms HexKangaroo.Eisenstein.pure_wild_60deg_exact_recovery
#print axioms HexKangaroo.Eisenstein.general_mu6_collision_equation
#print axioms HexKangaroo.Eisenstein.hex_ball_mu6_invariant
#print axioms HexKangaroo.Eisenstein.hex_shell_count
#print axioms HexKangaroo.Eisenstein.eisenstein_covolume_and_hex_norm_sandwich
#print axioms HexKangaroo.Eisenstein.equivariant_walk_lockstep
#print axioms HexKangaroo.Eisenstein.mu6_orbit_injective_nonzero
#print axioms HexKangaroo.Eisenstein.glv_subcritical_no_nontrivial_wrap
