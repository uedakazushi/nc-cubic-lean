/- Checking coordinate identities on local test algebras. -/
module
public import NcCubic.PaperRelativeGroupLift
public import NcCubic.PaperRelativeGroupKernel
import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family MvPolynomial
variable {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

theorem ext_local {a b : A}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
      f a = f b) : a = b := by
  by_contra ne
  obtain ⟨p,mp,hp⟩ := (Module.eqIdeal A a b).exists_le_maximal
    ((Ideal.ne_top_iff_one _).mpr (by change ¬ 1 * a = 1 * b; simpa using ne))
  let B := Localization.AtPrime p
  have he : algebraMap A B a = algebraMap A B b := h B (IsScalarTower.toAlgHom ℂ A B)
  obtain ⟨s,hs⟩ := (IsLocalization.eq_iff_exists p.primeCompl B).mp he
  exact s.2 (hp hs)

theorem ext_tuple {x y : Tuple N A}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
      f ∘ x = f ∘ y) : x = y :=
  funext fun i => ext_local fun B _ _ _ f => congrFun (h B f) i

theorem isPoint_local {x : Tuple N A}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
      IsPoint (f ∘ x)) : IsPoint x := by
  intro p hp
  apply ext_local
  intro B _ _ _ f
  rw [comp_aeval_apply,map_zero]
  exact h B f p hp

theorem IsPoint.mul (hN : 0 < N) {x y : Tuple N A} (hx : IsPoint x) (hy : IsPoint y) :
    IsPoint (compose x y) := by
  apply isPoint_local
  intro B _ _ _ f
  obtain ⟨g,hg⟩ := (hx.base f).lift_local hN
  obtain ⟨k,hk⟩ := (hy.base f).lift_local hN
  change IsPoint (f.toRingHom ∘ compose x y)
  rw [compose_base]
  change IsPoint (compose (f ∘ x) (f ∘ y))
  rw [← hg,← hk,← raw_mul]
  exact raw_point _

theorem IsPoint.inv (hN : 0 < N) {x : Tuple N A} (hx : IsPoint x) :
    IsPoint (inverse x) := by
  apply isPoint_local
  intro B _ _ _ f
  obtain ⟨g,hg⟩ := (hx.base f).lift_local hN
  change IsPoint (f.toRingHom ∘ inverse x)
  rw [inverse_base]
  change IsPoint (inverse (f ∘ x))
  rw [← hg,← raw_inv]
  exact raw_point _

end NcCubic.Paper.RelativeGroup
