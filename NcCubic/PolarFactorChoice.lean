/- Selecting two regular multipliers with a quadratic bound on the
number of linear constraints. -/
module
public import NcCubic.PolarFactorPlane
public import NcCubic.PolarFactorRegular

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial Module Family
variable {N h b : ℕ} {P : S N → Prop}

theorem size_plane (hb : 4*b < h*h) :
    b < finrank ℂ (homogeneousSubmodule (Fin 3) ℂ h) := by
  rw [finrank_homogeneousSubmodule,Fintype.card_fin,
    show 3 + h - 1 = h + 2 by omega,
    ← Nat.choose_symm (show h ≤ h+2 by omega),show h+2-h = 2 by omega,
    Nat.choose_two_right,show h+2-1=h+1 by omega]
  have h' : h*h < (h+2)*(h+1) := by nlinarith
  omega

theorem Large.plane (hP : Large h b P) (hN : 5 ≤ N) (hb : 4*b < h*h) (x y : Vec N) :
    ∃ p, p ≠ 0 ∧ P p ∧ Along x p ∧ Along y p := by
  obtain ⟨L,hs,hx,hy⟩ := projection hN x y
  let U := homogeneousSubmodule (Fin 3) ℂ h
  let T : U →ₗ[ℂ] S N := (Closure.pull L).toLinearMap.comp U.subtype
  have hi : Function.Injective T := by
    intro u v e
    change Closure.pull L u.val = Closure.pull L v.val at e
    apply Subtype.ext
    apply MvPolynomial.funext
    intro z
    obtain ⟨w,rfl⟩ := hs z
    rw [← Closure.eval_pull,← Closure.eval_pull,e]
  let B := finBasis ℂ U
  have hh (i) : (T (B i)).IsHomogeneous h :=
    (Closure.gradedPull L).map_mem (B i).property
  obtain ⟨p,hp,hn,hP⟩ := hP _ (size_plane hb) (T ∘ B)
    (B.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr hi)) hh
  have hle : Submodule.span ℂ (Set.range (T ∘ B)) ≤ T.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨B i,rfl⟩
  obtain ⟨u,rfl⟩ := hle hp
  exact ⟨_,hn,hP,along_pull x L hx (g := u.val) (d := h) u.property,
    along_pull y L hy (g := u.val) (d := h) u.property⟩

theorem nonzero_value {p : S N} (hp : p ≠ 0) : ∃ x, eval x p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun x => by rw [h,map_zero])

theorem choosePair (F : Equation N ℂ) (hN : 5 ≤ N) (h b : ℕ) (P : S N → Prop)
    (hb : 4*b < h*h) (hP : Large h b P) :
    ∃ p : Bool → S N, (∀ i, P (p i)) ∧ RegularPair (Q F (p false)) (Q F (p true)) := by
  obtain ⟨x,hx⟩ := nonzero_value (LinearAction.cubic_prime F (by omega)).ne_zero
  obtain ⟨p,hp,hp',hpx,_⟩ := hP.plane hN hb x x
  obtain ⟨y,hy⟩ := nonzero_value hp
  obtain ⟨q,hq,hq',hqx,hqy⟩ := hP.plane hN hb x y
  exact ⟨fun i => if i then q else p,fun i => by cases i; exact hp'; exact hq',
    hpx.regular hqx hqy hx (origin_zero F) hy hq⟩

end NcCubic.Paper.Polar.Formal
