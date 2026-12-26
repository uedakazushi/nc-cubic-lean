/- Every normalized transporter between two smooth cubics is unramified.
Over the ground field its coordinate algebra is finite étale. -/
module
public import NcCubic.PaperFixedPresentation
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut.Slice
open Family MvPolynomial
variable {N : ℕ} {S A B : Type*} [CommRing S] [CommRing A] [CommRing B]
  [Algebra ℂ S] [Algebra ℂ A]

theorem transport_unique (F E : Equation N A) (L : Functional N)
    (f : A →+* B) (hf : SquareZero f) (g h : Isom F E L)
    (he : Change.base f g.val = Change.base f h.val) : g = h := by
  let k := g.val * h.val⁻¹
  have hk : k ∈ stabilizer E := by
    change Change.cubic (g.val * h.val⁻¹) E.form = E.form
    refine (congrArg (Change.cubic k) h.property.1.symm).trans ?_
    rw [← Change.cubic_mul,show k * h.val = g.val from inv_mul_cancel_right _ _]
    exact g.property.1
  have hk' : Change.base f k = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
  have ht := infinitesimal_scalar E f hf hk hk'
  have hmul : k.1.val * h.val.1.val = g.val.1.val := congrArg
    (fun z : Change N A => z.1.val) (inv_mul_cancel_right g.val h.val)
  have hm := congrArg (fun M => M * h.val.1.val) ht
  simp only [smul_mul_assoc,sub_mul,hmul,one_mul] at hm
  have hzero : (k.2 : A) - 1 = 0 := by
    have hx := congrArg (measure L) hm
    simpa only [map_smul,map_sub,g.property.2,h.property.2,sub_self,mul_zero,smul_eq_mul,
      mul_one] using hx.symm
  rw [hzero,zero_smul] at hm
  apply Subtype.ext
  refine Prod.ext (Units.ext (sub_eq_zero.mp ?_)) (mul_inv_eq_one.mp (Units.ext
    (sub_eq_zero.mp hzero) : k.2 = 1))
  ext i j
  have hh := congrFun (congrFun hm i) j
  apply (nat_unit (A := A) 3 (by decide)).mul_left_cancel
  rw [Nat.cast_ofNat]
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,mul_zero] using hh

theorem unramified (F E : Equation N S) (L : Functional N) :
    Algebra.FormallyUnramified S (CoordinateRing F E L) := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro R _ _ I hI f g he
  let := Algebra.compHom R (algebraMap ℂ S)
  let : IsScalarTower ℂ S R := IsScalarTower.of_algebraMap_eq' rfl
  have hf : SquareZero (Ideal.Quotient.mk I) := by
    intro a b ha hb
    have h : a * b ∈ I ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha)
        (Ideal.Quotient.eq_zero_iff_mem.mp hb)
    rwa [hI,Ideal.mem_bot] at h
  apply (pointsEquiv F E L).injective
  apply transport_unique _ _ L (Ideal.Quotient.mk I) hf
  change Change.base _ (point F E L f).val = Change.base _ (point F E L g).val
  apply coords_injective
  rw [coords_base,coords_base,point_coords,point_coords]
  exact congrArg (fun h : CoordinateRing F E L →ₐ[S] R ⧸ I => h ∘ generator F E L) he

variable (F E : Equation N ℂ) (L : Functional N)

theorem finite : Module.Finite ℂ (CoordinateRing F E L) := by
  have := finiteType F E L
  have := unramified F E L
  exact Algebra.FormallyUnramified.finite_of_free _ _

theorem etale : Algebra.Etale ℂ (CoordinateRing F E L) := by
  have := finiteType F E L
  have := unramified F E L
  exact ⟨Algebra.FormallyEtale.of_formallyUnramified_of_field _ _,
    Algebra.FinitePresentation.of_finiteType.mp (finiteType F E L)⟩

def split : CoordinateRing F E L ≃ₐ[ℂ] PrimeSpectrum (CoordinateRing F E L) → ℂ :=
  have := etale F E L
  Algebra.FormallyEtale.equivPiOfIsSepClosed _ _

theorem finite_prime : Finite (PrimeSpectrum (CoordinateRing F E L)) := by
  have := finite F E L
  have : IsArtinianRing (CoordinateRing F E L) := .of_finite ℂ _
  infer_instance


theorem finite_homs : Finite (CoordinateRing F E L →ₐ[ℂ] ℂ) := by
  have := etale F E L
  have := finite_prime F E L
  exact Finite.of_equiv _ (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum ℂ
    (CoordinateRing F E L)).symm

theorem base_id : F.base (algebraMap ℂ ℂ) = F := by
  apply Equation.ext
  simp [Equation.base,MvPolynomial.map_id]

theorem finite_isom : Finite (Isom F E L) := by
  have := finite_homs F E L
  have h : Finite (Points F E L ℂ) := Finite.of_equiv _ (pointsEquiv F E L)
  unfold Points at h
  rwa [base_id,base_id] at h

end NcCubic.Paper.ProjectiveAut.Slice
