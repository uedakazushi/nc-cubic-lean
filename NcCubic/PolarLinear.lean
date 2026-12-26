/- Linearization from depth two and the triviality of the Picard
group of the punctured local cone. -/
module
public import NcCubic.PolarComponents
public import NcCubic.PolarDegree
public import NcCubic.PolarComposition
public import NcCubic.PolarSheaf
public import NcCubic.PaperLinearAction

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open AlgebraicGeometry CategoryTheory MvPolynomial Family LinearAction
open Stacks.Divisors (puncturedSpectrum)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ)
variable (hN : 3 ≤ n+1) (hd : (2 : ℕ∞) ≤ Module.depth (Local F) (m F) (Local F))
    (hPic : Subsingleton (puncturedSpectrum (Local F)).toScheme.picardGroup)

include hN hd hPic in
theorem lift_of_picard (φ : Aut (over F)) : ∃ d p, Lift F φ p d := by
  have := domain F hN
  obtain ⟨p,hp⟩ := chart_exists F φ hN
  obtain ⟨v,hv,h⟩ := exists_freeAway_of_picard hd hPic (germ F p)
    (hp.germ_ne hN) (hp.cover hN)
  obtain ⟨d,q,hh,hq,he⟩ := hp.globalize hN hd hv h
  exact ⟨d,q,hh,hq,he⟩

variable {F} {φ : Aut (over F)} {p q : Tuple (n+1)} {d e : ℕ}

include hN hd in
theorem Lift.degree_one (hp : Lift F φ p d) (hq : Lift F φ⁻¹ q e) : d = 1 := by
  have hc := hq.mul hp
  rw [inv_mul_cancel] at hc
  have hx : Everywhere F X := by
    intro x hx _
    rwa [value_X]
  have he := degree_eq hN hd (fun i => isHomogeneous_X ℂ i) hc.homogeneous hx hc.everywhere
    (hc.parallel_X hN)
  exact Nat.eq_one_of_dvd_one ⟨e,he⟩

theorem Lift.linear (hp : Lift F φ p 1) : ∃ g, Represents F φ g := by
  let g : Mat (n+1) := Matrix.of fun i j => eval (0 : Vec (n+1)) (pderiv j (p i))
  have he (x : Vec (n+1)) : g.mulVec x = value p x := by
    funext i
    change (∑ j, eval (0 : Vec (n+1)) (pderiv j (p i)) * x j) = eval x (p i)
    rw [CubicDifferential.eval_linear (hp.homogeneous i) x 0]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨g,?_⟩
  intro x hx hf
  rw [he]
  exact ⟨hp.everywhere x hx hf,hp.describes x hx hf _⟩

variable (F)

include hN hd hPic in
theorem linear_of_picard : Linear F := by
  intro φ
  obtain ⟨d,p,hp⟩ := lift_of_picard F hN hd hPic φ
  obtain ⟨e,q,hq⟩ := lift_of_picard F hN hd hPic φ⁻¹
  have he := hp.degree_one hN hd hq
  subst d
  exact hp.linear

end NcCubic.Paper.Polar
