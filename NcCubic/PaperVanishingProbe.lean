/- Evaluation of algebraic differential forms on a tuple of dual
number points over a common complex point. -/
module

public import NcCubic.PaperVanishingJet
public import NcCubic.PaperVanishingPair

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open TrivSqZeroExt exteriorPower
open Variety (Jet)
variable {R : Type} [CommRing R] (k : ℂ →+* R) (p : ℕ)

structure Probe where
  ev : R →+* ℂ
  jet : Fin p → R →+* Jet
  coeff : ∀ c, ev (k c) = c
  scalars : ∀ i c, jet i (k c) = inl c
  first : ∀ i f, (jet i f).fst = ev f

abbrev Omega := letI := k.toAlgebra; KaehlerDifferential ℂ R
abbrev Forms := ⋀[R]^p (Omega k)

def d := letI := k.toAlgebra; KaehlerDifferential.D ℂ R

def wedge (f : Fin p → R) : Forms k p := ιMulti R p (d k ∘ f)

theorem forms_induction {P : Forms k p → Prop} (w : Forms k p)
    (base : ∀ f : Fin p → R, P (wedge k p f)) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b)) (smul : ∀ (c : R) a, P a → P (c • a)) :
    P w := by
  let := k.toAlgebra
  have hs := exteriorPower.ιMulti_span_of_span R p (Omega k)
    (KaehlerDifferential.span_range_derivation ℂ R)
  have hm : w ∈ (⊤ : Submodule R (Forms k p)) := Submodule.mem_top
  rw [← hs] at hm
  induction hm using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,hg,rfl⟩ := h
    choose f hf using fun i => hg (Set.mem_range_self i)
    rw [show g = d k ∘ f from funext fun i => (hf i).symm]
    exact base f
  | zero => exact zero
  | add _ _ _ _ ha hb => exact add _ _ ha hb
  | smul c a _ ha => exact smul c a ha

namespace Probe
variable {k p} (P : Probe k p)

def deriv (i : Fin p) :
    letI := k.toAlgebra
    letI := P.ev.toAlgebra
    Derivation ℂ R ℂ := by
  letI := k.toAlgebra
  letI := P.ev.toAlgebra
  refine { toFun := fun f => (P.jet i f).snd
           map_add' := by intros; simp
           map_smul' := ?_
           map_one_eq_zero' := ?_
           leibniz' := ?_ }
  · intro z f
    rw [Algebra.smul_def]
    change (P.jet i (k z * f)).snd = z * _
    simp [P.scalars]
  · change (P.jet i 1).snd = 0
    simp
  · intro f g
    change (P.jet i (f*g)).snd = P.ev f * _ + P.ev g * _
    simp [P.first,mul_comm]

theorem tower : letI := k.toAlgebra; letI := P.ev.toAlgebra; IsScalarTower ℂ R ℂ := by
  let := k.toAlgebra
  let := P.ev.toAlgebra
  exact IsScalarTower.of_algebraMap_eq' (RingHom.ext fun c => (P.coeff c).symm)

def cot (i : Fin p) : letI := P.ev.toAlgebra; Omega k →ₗ[R] ℂ := by
  letI := k.toAlgebra
  letI := P.ev.toAlgebra
  letI := P.tower
  exact (P.deriv i).liftKaehlerDifferential

theorem cot_d (i : Fin p) (f : R) : P.cot i (d k f) = (P.jet i f).snd := by
  let := k.toAlgebra
  let := P.ev.toAlgebra
  let := P.tower
  exact (P.deriv i).liftKaehlerDifferential_comp_D f

def determinant (R : Type) [CommRing R] [Algebra R ℂ] (p : ℕ) :
    (Fin p → ℂ) [⋀^Fin p]→ₗ[R] ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap.restrictScalars R
  map_eq_zero_of_eq' := Matrix.detRowAlternating.map_eq_zero_of_eq'

def value : letI := P.ev.toAlgebra; Forms k p →ₗ[R] ℂ := by
  letI := P.ev.toAlgebra
  exact alternatingMapLinearEquiv ((determinant R p).compLinearMap (LinearMap.pi P.cot))

theorem value_wedge (f : Fin p → R) :
    P.value (wedge k p f) = (Matrix.of fun i j => (P.jet j (f i)).snd).det := by
  let := P.ev.toAlgebra
  rw [value,wedge,alternatingMapLinearEquiv_apply_ιMulti]
  change (Matrix.of fun i j => P.cot j (d k (f i))).det = _
  simp_rw [cot_d]

theorem value_smul (r : R) (w : Forms k p) :
    P.value (r • w) = P.ev r * P.value w := by
  let := P.ev.toAlgebra
  exact P.value.map_smul r w

end Probe
end NcCubic.Paper.LowTwist
