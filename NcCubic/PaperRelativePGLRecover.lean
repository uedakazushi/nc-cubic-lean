/- A projective arrow carrying the line of F to the line of G
has a canonical weighted lift carrying the chosen generator F to G.
The third powers of this lift can be recovered polynomially from
mixed coordinates and splittings of the two unimodular vectors. -/
module
public import NcCubic.PaperRelativePGLLaw
public import NcCubic.PaperRelativeActionCubic

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open MvPolynomial Family
open RelativeGroup (Entry cubic third)
attribute [local instance] coeffFintype
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

def expand (x : Tuple N A) (i j k : Entry N) : RelativeGroup.Tuple N A
  | .inl _ => 0
  | .inr (_,a,b,c) => mixed x i a * mixed x j b * mixed x k c

theorem expand_base (f : A →+* B) (x : Tuple N A) (i j k : Entry N) :
    f ∘ expand x i j k = expand (f ∘ x) i j k := by
  funext v
  rcases v with a | ⟨u,a,b,c⟩ <;> simp only [Function.comp_apply,expand,mixed,map_mul,map_zero]

theorem expanded_third (g : Change N A) (i j k a b c : Entry N) :
    third (expand (raw g) i j k) false a b c =
      third (RelativeGroup.raw g) true i j k * third (RelativeGroup.raw g) false a b c := by
  change mixed (raw g) i a * mixed (raw g) j b * mixed (raw g) k c = _
  rw [mixed_raw,mixed_raw,mixed_raw,RelativeGroup.third_raw,RelativeGroup.third_raw,
    ← one_mul ((_ * _) * _),
    ← show RelativeGroup.weight g true * RelativeGroup.weight g false = 1 from Units.inv_mul _]
  ring

theorem expanded_cubic (g : Change N A) {F : Form N A} (hF : F.IsHomogeneous 3)
    (i j k : Entry N) :
    cubic (expand (raw g) i j k) F =
      C (third (RelativeGroup.raw g) true i j k) * Change.cubic g F := by
  rw [← RelativeGroup.cubic_raw _ hF]
  simp only [RelativeGroup.cubic,RelativeGroup.monomialAction,Finset.mul_sum,expanded_third,
    map_mul,mul_assoc]

def recoverPositive (x : Tuple N A) (F : Form N A) (d : Coeff N → A) (i j k : Entry N) :=
  ∑ t, d t * coefficients (cubic (expand x i j k) F) t

theorem recoverPositive_base (f : A →+* B) (x : Tuple N A) (F : Form N A) (d : Coeff N → A)
    (i j k : Entry N) :
    f (recoverPositive x F d i j k) =
      recoverPositive (f ∘ x) (map f F) (f ∘ d) i j k := by
  simp only [recoverPositive,map_sum,map_mul,Function.comp_apply,coefficients,
    ← coeff_map,RelativeGroup.cubic_base,expand_base]

theorem recoverPositive_raw (g : Change N A) {F G : Form N A} (hF : F.IsHomogeneous 3)
    (h : Change.cubic g F = G) {d : Coeff N → A} (hd : ∑ t, d t * coefficients G t = 1)
    (i j k : Entry N) :
    recoverPositive (raw g) F d i j k = third (RelativeGroup.raw g) true i j k := by
  simp only [recoverPositive,expanded_cubic g hF,h,coefficients,coeff_C_mul]
  simpa only [coefficients,Finset.mul_sum,mul_left_comm,mul_one] using
    congrArg (third (RelativeGroup.raw g) true i j k * ·) hd

def recover (x : Tuple N A) (F G : Form N A) (d e : Coeff N → A) : RelativeGroup.Tuple N A
  | .inl ij => x ij
  | .inr (true,i,j,k) => recoverPositive x F e i j k
  | .inr (false,i,j,k) => recoverPositive (inverse x) G d i.swap j.swap k.swap

theorem recover_base (f : A →+* B) (x : Tuple N A) (F G : Form N A) (d e : Coeff N → A) :
    f ∘ recover x F G d e =
      recover (f ∘ x) (map f F) (map f G) (f ∘ d) (f ∘ e) := by
  funext v
  rcases v with a | ⟨_|_,i,j,k⟩ <;>
    simp only [Function.comp_apply,recover,recoverPositive_base,inverse_base]

theorem recover_raw (g : Change N A) {F G : Form N A}
    (hF : F.IsHomogeneous 3) (hG : G.IsHomogeneous 3)
    (h : Change.cubic g F = G) {d e : Coeff N → A} (hd : ∑ t, d t * coefficients F t = 1)
    (he : ∑ t, e t * coefficients G t = 1) :
    recover (raw g) F G d e = RelativeGroup.raw g := by
  funext v
  rcases v with a | ⟨_|_,i,j,k⟩
  · rfl
  · have hr : Change.cubic g⁻¹ G = F := by rw [← h,← Change.cubic_mul,inv_mul_cancel,Change.cubic_one]
    rw [recover,← raw_inv,recoverPositive_raw _ hG hr hd,RelativeGroup.raw_inv]
    rfl
  · exact recoverPositive_raw _ hF h he _ _ _

end NcCubic.Paper.RelativePGL
