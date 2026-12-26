/- The part of a finite module supported at the vertex is finite
dimensional over the ground field. This bounds every obstruction
space needed to extend a finite collection of sections. -/
module
public import NcCubic.PolarDepthPowers
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial
variable {A M ι : Type} [CommRing A] [AddCommGroup M] [Module A M]

def supported (t : ι → A) (M : Type) [AddCommGroup M] [Module A M] : Submodule A M where
  carrier := {x | ∀ i, ∃ n : ℕ, t i ^ n • x = 0}
  zero_mem' i := ⟨0,by simp⟩
  add_mem' {x y} hx hy i := by
    obtain ⟨r,h⟩ := hx i
    obtain ⟨s,k⟩ := hy i
    exact ⟨r+s,by rw [smul_add,pow_add,mul_smul,smul_comm,h,smul_zero,mul_smul,k,
      smul_zero,zero_add]⟩
  smul_mem' a x hx i := by
    obtain ⟨r,h⟩ := hx i
    exact ⟨r,by rw [smul_comm,h,smul_zero]⟩

theorem uniform [Module.Finite A M] {a : A} (h : ∀ x : M, ∃ n : ℕ, a^n • x = 0) :
    a ∈ (Module.annihilator A M).radical := by
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := A) (M := M))
  choose n hn using h
  refine ⟨s.sup n,?_⟩
  rw [← Submodule.annihilator_top,← hs,Submodule.mem_annihilator_span]
  intro x
  obtain ⟨m,hm⟩ := le_iff_exists_add'.mp (Finset.le_sup (f := n) x.2)
  rw [hm,pow_add,mul_smul,hn,smul_zero]

variable {N : ℕ} {f : S N}

theorem integral_poly {B : Type} [CommRing B] [Algebra ℂ B] (q : S N →ₐ[ℂ] B)
    (h : ∀ i, IsNilpotent (q (X i))) (p : S N) : IsIntegral ℂ (q p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show C c = algebraMap ℂ (S N) c from rfl,q.commutes]
    exact isIntegral_algebraMap
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | mul_X p i hp =>
    rw [map_mul]
    apply hp.mul
    obtain ⟨k,hz⟩ := h i
    exact IsIntegral.of_pow (Nat.succ_pos k) (by rw [pow_succ,hz,zero_mul]; exact isIntegral_zero)

theorem finite_quotient {I : Ideal (R f)} (h : point f ≤ I.radical) :
    Module.Finite ℂ (R f ⧸ I) := by
  refine (Algebra.finite_iff_isIntegral_and_finiteType (R := ℂ) (A := R f ⧸ I)).mpr ⟨⟨?_⟩,inferInstance⟩
  intro a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  let q := (Ideal.Quotient.mkₐ ℂ I).comp (Ideal.Quotient.mkₐ ℂ (rel f))
  refine integral_poly (N := N) (B := R f ⧸ I) q (fun i => ?_) p
  obtain ⟨k,hk⟩ := h (Ideal.mem_map_of_mem (red f) (Ideal.subset_span (Set.mem_range_self i)))
  refine ⟨k,?_⟩
  change Ideal.Quotient.mk I (red f (X i)) ^ k = 0
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hk

theorem finite_of_radical {V : Type} [AddCommGroup V] [Module (R f) V] [Module ℂ V]
    [IsScalarTower ℂ (R f) V] [Module.Finite (R f) V]
    (h : point f ≤ (Module.annihilator (R f) V).radical) :
    Module.Finite ℂ V := by
  let B := R f ⧸ Module.annihilator (R f) V
  let : Module B V := Module.quotientAnnihilator
  have : Module.Finite ℂ B := finite_quotient h
  have ht := Module.isTorsionBySet_annihilator (R f) V
  let : IsScalarTower (R f) B V := ht.isScalarTower
  let : IsScalarTower ℂ B V := ht.isScalarTower
  have : Module.Finite B V := .of_restrictScalars_finite (R f) B V
  exact Module.Finite.trans B V

theorem finite_supported {V : Type} [AddCommGroup V] [Module (R f) V] [Module ℂ V]
    [IsScalarTower ℂ (R f) V] [Module.Finite (R f) V]
    {t : ι → S N} (h : Covers f t) :
    Module.Finite ℂ (supported (fun i => red f (t i)) V) := by
  apply finite_of_radical (f := f)
  apply h.trans
  rw [Ideal.radical_le_radical_iff,Ideal.span_le,Set.range_subset_iff]
  intro i
  apply uniform
  intro x
  obtain ⟨n,hn⟩ := x.property i
  exact ⟨n,Subtype.ext hn⟩

end NcCubic.Paper.Polar.Formal
