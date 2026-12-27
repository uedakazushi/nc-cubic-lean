/- Simultaneous spreading of an arrow and its prescribed projective
coordinates. Matching the coordinates as ring elements allows
nonreduced bases. -/
module
public import NcCubic.PolarSpreadGlue

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open CategoryTheory Family
open SchemeAut (over)
open RelativePGL (Tuple raw raw_base)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} {A : Type} [CommRing A] (p : Ideal A) [p.IsPrime]

namespace Spread

theorem shrink_tuple {ι : Type} [Fintype ι] (t : p.primeCompl)
    (x y : ι → Neighbourhood p t) (h : germ p t ∘ x = germ p t ∘ y) :
    ∃ u : p.primeCompl, nextMap p t u ∘ x = nextMap p t u ∘ y := by
  have hz (i : ι) : germ p t (x i - y i) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrFun h i
  choose w hw using fun i => annihilate p t _ (hz i)
  let u := ∏ i, w i
  refine ⟨u,funext fun i => ?_⟩
  have hwv : (w i : A) ∣ (u : A) :=
    map_dvd (Submonoid.subtype p.primeCompl) (Finset.dvd_prod_of_mem w (Finset.mem_univ i))
  have hu : IsUnit (algebraMap A (Neighbourhood p (t*u)) (w i : A)) :=
    IsLocalization.Away.isUnit_of_dvd ((t:A) * (u:A)) (dvd_mul_of_dvd_right hwv _)
  apply sub_eq_zero.mp
  apply hu.mul_left_cancel
  rw [Function.comp_apply,Function.comp_apply,← map_sub,mul_zero,← next_algebraMap p t u,
    ← map_mul,hw,map_zero]

end Spread

open Spread

variable (F G : Equation (n+1) A) (x : Tuple (n+1) A)

def LiftsOn (t : A) : Prop :=
  ∃ k : Change (n+1) (Localization.Away t),
    raw k = algebraMap A _ ∘ x ∧
    Change.cubic k (F.base (algebraMap A _)).form = (G.base (algebraMap A _)).form

def LiftsAt (p : Ideal A) [p.IsPrime] : Prop :=
  ∃ g : Change (n+1) (Localization.AtPrime p),
    raw g = algebraMap A _ ∘ x ∧
    Change.cubic g (F.base (algebraMap A _)).form = (G.base (algebraMap A _)).form

theorem lifts_near (h : LiftsAt F G x p) :
    ∃ t : A, t ∉ p ∧ LiftsOn F G x t := by
  obtain ⟨g,hx,hg⟩ := h
  obtain ⟨a,ha,f,k,hf,hk,he⟩ := spread F G p g hg
  let t : p.primeCompl := ⟨a,ha⟩
  have ed : germ p t = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    rw [hf]
    exact germ_comp p t
  have eh : germ p t ∘ raw k = germ p t ∘ (algebraMap A (Neighbourhood p t) ∘ x) := by
    rw [ed,← raw_base,he,hx]
    exact funext fun i => (DFunLike.congr_fun hf (x i)).symm
  obtain ⟨u,hu⟩ := shrink_tuple p t _ _ eh
  refine ⟨↑(t*u),(t*u).property,Change.base (nextMap p t u) k,?_,?_⟩
  · rw [raw_base,hu]
    exact funext fun i => next_algebraMap p t u (x i)
  · apply sub_eq_zero.mp
    change error F G p (t*u) (Change.base (nextMap p t u) k) = 0
    rw [← error_next]
    exact (congrArg _ (sub_eq_zero.mpr hk)).trans (map_zero _)

theorem lifts_cover (h : ∀ p : Ideal A, [p.IsPrime] → LiftsAt F G x p) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ t ∈ s, LiftsOn F G x t := by
  apply Neighborhood.finite_cover_of_maximal
  intro p _
  exact lifts_near p F G x (h p)

end NcCubic.Paper.Moving
