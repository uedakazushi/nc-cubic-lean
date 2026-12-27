/- Successive lifting to all powers of an ideal. Each coordinate
change specializes to the original representative, including its scalar. -/
module
public import NcCubic.PolarMovingSquare

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open SchemeAut (over)
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {F G : Equation (n+1) A} (φ : over F ≅ over G)

abbrev modulo (I : Ideal A) :=
  change F G (F.base (Ideal.Quotient.mk I)) (G.base (Ideal.Quotient.mk I))
    (Ideal.Quotient.mk I) rfl rfl φ

variable [Algebra ℂ A] (hN : 4 ≤ n+1) (F' G' : Equation (n+1) B)
  (e : A →+* B) (hF : F'.form = map e F.form) (hG : G'.form = map e G.form)
  (he : Function.Surjective e) (g : Change (n+1) B)
  (hs : Induces (change F G F' G' e hF hG φ) g)

include hN he hs in
theorem lift_step (I : Ideal A) (hi : I ≤ RingHom.ker e) (hm : RingHom.ker e ^ 2 ≤ I) :
    ∃ k : Change (n+1) (A ⧸ I),
      Change.base (Ideal.Quotient.lift I e hi) k = g ∧ Induces (modulo φ I) k := by
  let r := Ideal.Quotient.mk I
  let f := Ideal.Quotient.lift I e hi
  have hf : Function.Surjective f := Ideal.Quotient.lift_surjective_of_surjective I hi he
  have hk : RingHom.ker f ^ 2 = ⊥ := by
    rw [Ideal.ker_quotient_lift e hi,← Ideal.map_pow]
    exact Ideal.map_mk_eq_bot_of_le hm
  have hfr : f.comp r = e := Ideal.Quotient.lift_comp_mk I e hi
  have hfF : F'.form = map f (F.base r).form := by
    change F'.form = map f (map r F.form)
    rw [map_map,hfr,hF]
  have hfG : G'.form = map f (G.base r).form := by
    change G'.form = map f (map r G.form)
    rw [map_map,hfr,hG]
  apply squareZero (modulo φ I) hN f hf hk F' G' hfF hfG g
  rw [modulo,change_comp F G _ _ r rfl rfl F' G' f hfF hfG e hF hG hfr]
  exact hs

def residueMap (J : Ideal A) (e : A →+* B) (hj : RingHom.ker e = J)
    (d : ℕ) (hd : 1 ≤ d) : (A ⧸ J^d) →+* B :=
  Ideal.Quotient.lift (J^d) e
    (show J^d ≤ RingHom.ker e from
      (Ideal.pow_le_pow_right hd : J^d ≤ J^1).trans (by rw [pow_one,hj]))

omit [Algebra ℂ A] in
theorem residueMap_mk (J : Ideal A) (e : A →+* B) (hj : RingHom.ker e = J)
    (d : ℕ) (hd : 1 ≤ d) (x : A) :
    residueMap J e hj d hd (Ideal.Quotient.mk (J^d) x) = e x := rfl

include hN he hs in
theorem modulo_pow (J : Ideal A) (hj : RingHom.ker e = J) (d : ℕ) (hd : 1 ≤ d) :
    ∃ k : Change (n+1) (A ⧸ J^d),
      Change.base (residueMap J e hj d hd) k = g ∧ Induces (modulo φ (J^d)) k := by
  induction d, hd using Nat.le_induction with
  | base =>
    exact lift_step φ hN F' G' e hF hG he g hs (J^1) (by rw [pow_one,hj])
      (by rw [hj]; exact Ideal.pow_le_pow_right (by decide))
  | succ d hd ih =>
    obtain ⟨k,hk,hφ⟩ := ih
    let f := Ideal.Quotient.mk (J^d)
    have h1 : J^(d+1) ≤ RingHom.ker f := by
      rw [Ideal.mk_ker]
      exact Ideal.pow_le_pow_right (by omega)
    have h2 : RingHom.ker f ^ 2 ≤ J^(d+1) := by
      rw [Ideal.mk_ker,← pow_mul]
      exact Ideal.pow_le_pow_right (by omega)
    obtain ⟨l,hl,hψ⟩ := lift_step φ hN (F.base f) (G.base f) f rfl rfl
      Ideal.Quotient.mk_surjective k hφ (J^(d+1)) h1 h2
    have hcomp : (residueMap J e hj d hd).comp (Ideal.Quotient.lift _ f h1) =
        residueMap J e hj (d+1) (by omega) := by
      apply RingHom.ext
      intro x
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    refine ⟨l,?_,hψ⟩
    rw [← hcomp,← Change.base_comp,hl,hk]

include hN he hs in
theorem nilpotent (hJ : IsNilpotent (RingHom.ker e)) :
    ∃ k : Change (n+1) A, Change.base e k = g ∧ Induces φ k := by
  obtain ⟨d,hd⟩ := hJ
  let I := RingHom.ker e ^ (d+1)
  let r := Ideal.Quotient.mk I
  have hr : RingHom.ker r ^ 2 = ⊥ := by
    rw [Ideal.mk_ker,show I = ⊥ by simp [I,pow_succ,hd],pow_two]
    exact Ideal.bot_mul _
  obtain ⟨k,hk,hφ⟩ := modulo_pow φ hN F' G' e hF hG he g hs
    (RingHom.ker e) rfl (d+1) (by omega)
  obtain ⟨l,hl,hψ⟩ := squareZero φ hN r Ideal.Quotient.mk_surjective hr
    (F.base r) (G.base r) rfl rfl k hφ
  have hcomp : (residueMap (RingHom.ker e) e rfl (d+1) (by omega)).comp r = e := rfl
  refine ⟨l,?_,hψ⟩
  exact (congrArg (fun f => Change.base f l) hcomp).symm.trans (by
    rw [← Change.base_comp,hl,hk])

include hN he in
theorem modulo_pow_identity (H : Equation (n+1) B)
    (hF : H.form = map e F.form) (hG : H.form = map e G.form)
    (hs : change F G H H e hF hG φ = Iso.refl _)
    (J : Ideal A) (hj : RingHom.ker e = J) (d : ℕ) (hd : 1 ≤ d) :
    ∃ k : Change (n+1) (A ⧸ J^d),
      Change.base (residueMap J e hj d hd) k = 1 ∧ Induces (modulo φ (J^d)) k :=
  modulo_pow φ hN H H e hF hG he 1 (hs.symm ▸ Induces.refl H) J hj d hd

end NcCubic.Paper.Moving
