/- Reduction of equality of automorphisms to a nilpotent quotient. -/
module
public import NcCubic.PaperAutSquareZero
public import Mathlib.RingTheory.Noetherian.Nilpotent

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family MvPolynomial
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (F : Equation (n+1) A)
  (φ : Aut (over F)) (hN : 5 ≤ n+1)

abbrev modulo (J : Ideal A) :=
  change F (F.base (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J) rfl φ

include hN in
theorem modulo_pow (J : Ideal A) (hs : modulo F φ J = 1) (d : ℕ) (hd : 1 ≤ d) :
    modulo F φ (J^d) = 1 := by
  induction d, hd using Nat.le_induction with
  | base => exact Eq.subst (motive := fun K : Ideal A => modulo F φ K = 1) (pow_one J).symm hs
  | succ d hd ih =>
    let f := Ideal.Quotient.mk (J^(d+1))
    let g := Ideal.Quotient.mk (J^d)
    have he : J^(d+1) ≤ J^d := Ideal.pow_le_pow_right (by omega)
    let e := Ideal.Quotient.factor he
    have hk : RingHom.ker e ^ 2 = ⊥ := by
      rw [Ideal.Quotient.factor_ker,← Ideal.map_pow,← pow_mul,eq_bot_iff]
      exact (Ideal.map_mono (Ideal.pow_le_pow_right (show d+1 ≤ d*2 by omega))).trans
        (Ideal.map_quotient_self _).le
    have h : (F.base g).form = map e (F.base f).form := by
      change map g F.form = map e (map f F.form)
      rw [map_map,Ideal.Quotient.factor_comp_mk]
    apply squareZero (F.base f) _ hN (F.base g) e h (Ideal.Quotient.factor_surjective _) hk
    exact (change_comp F (F.base f) f rfl (F.base g) e h g rfl
      (Ideal.Quotient.factor_comp_mk _) φ).trans ih

include hN in
theorem nilpotent (J : Ideal A) (hJ : IsNilpotent J) (hs : modulo F φ J = 1) : φ = 1 := by
  obtain ⟨d,hd⟩ := hJ
  have hk : RingHom.ker (Ideal.Quotient.mk (J^(d+1))) ^ 2 = ⊥ := by
    rw [Ideal.mk_ker,pow_succ J d,hd,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    rfl
  exact squareZero F φ hN _ _ rfl Ideal.Quotient.mk_surjective hk
    (modulo_pow F φ hN J hs (d+1) (by omega))

include hN in
theorem reduction [IsNoetherianRing A] (hs : modulo F φ (nilradical A) = 1) : φ = 1 :=
  nilpotent F φ hN _ (IsNoetherianRing.isNilpotent_nilradical A) hs

end NcCubic.Paper.SchemeAut
