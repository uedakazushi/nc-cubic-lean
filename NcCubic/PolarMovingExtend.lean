/- If a base localization acts on a test ring, extending the scalars
of its chart preserves the restriction of the bracket. -/
module
public import NcCubic.PolarMovingPush

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open Family MvPolynomial JacobiEquations
open SchemeAut (Restriction)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {n : ℕ} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {F : Equation (n+1) A} {G : Equation (n+1) B} {i j : Fin (n+1)}
    {U : Biderivation F i} {s : F.Chart i →+* R} (D : Restriction U s)
    (V : Biderivation G j) (t : G.Chart j →+* R)
    (hc : ∀ b z, D.op (t (G.chart j (C b))) z = 0)

include hc in
theorem restrict_coordinate (y : G.Chart j)
    (h : ∀ k, D.op (t (G.chart j (X k))) (t y) = t (V.op (G.chart j (X k)) y))
    (x : G.Chart j) : D.op (t x) (t y) = t (V.op x y) := by
  obtain ⟨p,rfl⟩ := G.chart_surjective j x
  induction p using MvPolynomial.induction_on with
  | C a => rw [hc,V.const,map_zero]
  | add p q hp hq => rw [map_add,map_add,D.add,V.add,map_add,hp,hq]
  | mul_X p k hp => rw [map_mul,map_mul,D.leibniz,V.leibniz,map_add,map_mul,map_mul,hp,h]

include hc in
theorem restrict_entries
    (h : ∀ k l, D.op (t (G.chart j (X k))) (t (G.chart j (X l))) = t (V.entry k l))
    (x y : G.Chart j) : D.op (t x) (t y) = t (V.op x y) := by
  apply restrict_coordinate D V t hc y _ x
  intro k
  rw [D.skew,V.skew,map_neg,restrict_coordinate D V t hc _ (fun l => h l k)]

variable [Algebra A B] (S : Submonoid A) [IsLocalization S B]
    (u : (F.base (algebraMap A B)).Chart i →+* R)
    (hu : u.comp (F.baseChart (algebraMap A B) i) = s)

include S hu in
theorem localized_constant (b : B) (z : R) :
    D.op (u ((F.base (algebraMap A B)).chart i (C b))) z = 0 := by
  let k := u.comp (algebraMap B ((F.base (algebraMap A B)).Chart i))
  have h (a : A) : D.op (k (algebraMap A B a)) z = 0 := by
    have he := DFunLike.congr_fun hu (F.chart i (C a))
    rw [RingHom.comp_apply,Equation.baseChart_chart,map_C] at he
    exact (congrArg (fun x => D.op x z) he).trans (D.rel a z)
  change D.op (k b) z = 0
  obtain ⟨⟨a,r⟩,hr⟩ := IsLocalization.surj S b
  have hd := D.leibniz (k b) (k (algebraMap A B r)) z
  rw [← map_mul,hr,h,h,mul_zero,zero_add] at hd
  exact ((IsLocalization.map_units B r).map k).mul_left_cancel (hd.symm.trans (mul_zero _).symm)

variable [Algebra ℂ A] [Algebra ℂ B]

def extendRestriction (F : Equation (n+1) A) (P : Exterior (n+1) A)
    {i : Fin (n+1)} {s : F.Chart i →+* R} (D : Restriction ((F.bivector P).bracket i) s)
    (S : Submonoid A) [IsLocalization S B] (u : (F.base (algebraMap A B)).Chart i →+* R)
    (hu : u.comp (F.baseChart (algebraMap A B) i) = s) :
    Restriction (((F.base (algebraMap A B)).bivector (tensorBase (algebraMap A B) P)).bracket i)
      u where
  op := D.op
  add := D.add
  skew := D.skew
  leibniz := D.leibniz
  rel := localized_constant D S u hu
  restrict := by
    apply restrict_entries D _ u (localized_constant D S u hu)
    intro k l
    let e := algebraMap A B
    have reach (x : F.Chart i) : s x = u (F.baseChart e i x) := DFunLike.congr_fun hu.symm x
    have he := D.restrict (F.chart i (X k)) (F.chart i (X l))
    rw [reach,reach,reach] at he
    have hb := F.values_base e P i (F.chart i (X k)) (F.chart i (X l))
    have hf := he.trans (congrArg u hb)
    simp only [Equation.baseChart_chart,map_X] at hf
    exact hf

end NcCubic.Paper.Moving
