/- The fixed Fermat component indexed by a partition with k parts
has a dense set lying over the relative rank 2k stratum. -/
module
public import NcCubic.PaperFixedSpecialization
public import NcCubic.PaperFermatRankTable
public import NcCubic.PaperFermatStackMonomial
public import NcCubic.PaperStackRelativeGeneric

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open AlgebraicGeometry CategoryTheory Symmetry
open RelativePGL RelativeFibre StackQuotient
open JacobiEquations (parametersEquiv)
attribute [local instance] MvPolynomial.gradedAlgebra Suitable.pointTopology
set_option maxHeartbeats 670000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (hn : 3 ≤ n) (ρ : Partition (n+2))

def fibreTensor (x : Fixed (n+2) →ₐ[ℂ] ℂ) :=
  parametersEquiv (n+2) ℂ ℂ (ambient x)

include hn in
theorem fibreTensor_ne (x : Fixed (n+2) →ₐ[ℂ] ℂ)
    (hx : complexPoint x ∈ bigCell (by omega) ρ) :
    fibreTensor x ≠ 0 := by
  have he := ((complex_big_iff (by omega) ρ x).mp hx).2 (owner ρ 0)
  intro ht
  apply he
  rw [u_eval]
  unfold fibreTensor at ht
  rw [ht,map_zero]

include hn in
theorem point_in_stratum (x : Fixed (n+2) →ₐ[ℂ] ℂ)
    (hx : complexPoint x ∈ bigCell (by omega) ρ) (i : Relative.Index (n+2)) :
    Relative.point (cubic (n+2)) (fibreTensor x) ∈
      Relative.stratum (n+2) (Relative.count i) ↔ count ρ = Relative.count i := by
  have hne := fibreTensor_ne hn ρ x hx
  have hr : Generic.Rank (inclusion n) (cubic (n+2)) (homogeneous _) (cubicIdeal n)
      (realize hn (tensor x)) (2*count ρ) := by
    apply (rank_at hn ρ x hx).2.mono
    exact fun _ _ _ h i hi => (h.2 i hi).2
  rw [Relative.point_stratum_iff_rank (inclusion n) (by omega) _ (cubic_ne (by omega))
    (homogeneous _) (cubicIdeal n)]
  constructor
  · rintro ⟨_,_,h⟩
    have e := Generic.unique (inclusion n) (cubic (n+2)) (homogeneous _) (cubicIdeal n)
      (realize hn (tensor x)) hr (s := 2*Relative.count i) h
    omega
  · intro e
    rw [← e]
    exact ⟨hne,point_poisson hn x,hr⟩

variable {C : BigFppfSite.{0}} (s : Supports C (Nat.succ_pos (n+1)))

def onPairs (s : Supports C (Nat.succ_pos (n+1))) :
    PrimeSpectrum (Fixed (n+2)) → s.pair.points :=
  s.project ∘ RelativeScheme.space (Nat.succ_pos (n+1)) ∘
    (RelativeFibre.inclusion (equation (n+2)) (Nat.succ_pos (n+1))).left

include hn in
theorem projection_stratum_iff (x : Fixed (n+2) →ₐ[ℂ] ℂ)
    (hx : complexPoint x ∈ bigCell (by omega) ρ) (i : Relative.Index (n+2)) :
    onPairs s (complexPoint x) ∈ s.stackStratum i ↔ count ρ = Relative.count i := by
  let hN := Nat.succ_pos (n+1)
  let F := equation (n+2)
  let y := (RelativeFibre.inclusion F hN).left (fixedPoint F x)
  change RelativeScheme.space hN y ∈ s.project ⁻¹' s.stackStratum i ↔ _
  rw [s.project_preimage (by omega)]
  change (RelativeScheme.space hN y).val ∈ Relative.stratum (n+2) (Relative.count i) ↔ _
  rw [show (RelativeScheme.space hN y).val =
    Relative.point F.form (Family.solutions F.form x).val from inclusion_at F hN x]
  exact point_in_stratum hn ρ x hx i

end NcCubic.Paper.Fermat
