/- A natural first-order motion at the identity induces a global vector
field. Its value at any affine test point is the actual derivative there. -/
module
public import NcCubic.PaperToricFields
public import NcCubic.PaperToricPoints
public import NcCubic.PaperToricDual

@[expose] public noncomputable section
namespace NcCubic.Paper.Infinitesimal
open AlgebraicGeometry CategoryTheory Geometry VectorFields TrivSqZeroExt
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

structure Motion (f : X ⟶ Spec (CommRingCat.of ℂ)) where
  move : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Point f R → Point f (DualNumber R)
  zero : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (p : Point f R),
    (move p).map (reduce R) = p
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (p : Point f R) (e : R →ₐ[ℂ] S), (move p).map (dualMap e) = move (p.map e)

namespace Motion
variable (m : Motion f)

theorem stays {p : Point f R} {U : X.Opens} (h : p.In U) : (m.move p).In U := by
  have hh : ((m.move p).map (reduce R)).In U := by rw [m.zero]; exact h
  intro x _
  obtain ⟨y,hy⟩ := spec_reduce_surjective (R := R) x
  subst x
  exact hh (TopologicalSpace.Opens.mem_top y)

theorem value_fst (p : Point f R) (U : X.Opens) (h : p.In U) (a : Γ(X,U)) :
    ((m.move p).value U (m.stays h) a).fst = p.value U h a := by
  exact ((m.move p).value_map (reduce R) U (m.stays h) a).symm.trans
    (Point.value_congr (m.zero p) U _ _ a)

def lift (U : X.affineOpens) : Γ(X,U.val) →+* DualNumber Γ(X,U.val) := by
  letI : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  exact (m.move (Point.universal f U)).value U.val (m.stays (Point.universal_in f U))

theorem lift_fst (U : X.affineOpens) (a : Γ(X,U.val)) : (m.lift U a).fst = a := by
  let : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  exact (m.value_fst (Point.universal f U) U.val (Point.universal_in f U) a).trans
    (Point.value_universal f U a)

theorem lift_const (U : X.affineOpens) (c : ℂ) :
    m.lift U (AffineSmoothness.coefficientMap f U.val c) =
      inl (AffineSmoothness.coefficientMap f U.val c) := by
  let : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  exact (m.move (Point.universal f U)).value_const U.val (m.stays (Point.universal_in f U)) c

def derivative (U : X.affineOpens) : Der f U.val := by
  letI : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  apply Derivation.mk' {
    toFun := fun a => (m.lift U a).snd
    map_add' := by intro x y; simp
    map_smul' := ?_ }
  · intro a b
    change (m.lift U (a*b)).snd = a * (m.lift U b).snd + b * (m.lift U a).snd
    rw [map_mul,DualNumber.snd_mul,m.lift_fst,m.lift_fst,mul_comm _ b]
  · intro c a
    change (m.lift U (AffineSmoothness.coefficientMap f U.val c * a)).snd =
      AffineSmoothness.coefficientMap f U.val c * (m.lift U a).snd
    rw [map_mul,m.lift_const,DualNumber.snd_mul,fst_inl,snd_inl,zero_mul,add_zero]

theorem value_derivative (p : Point f R) (U : X.affineOpens) (h : p.In U.val)
    (a : Γ(X,U.val)) :
    p.value U.val h (m.derivative U a) = ((m.move p).value U.val (m.stays h) a).snd := by
  let : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  let e := p.algValue U.val h
  let q := Point.universal f U
  have he : (m.move q).map (dualMap e) = m.move p :=
    (m.natural q e).trans (congrArg m.move (p.map_universal U h))
  have hq := m.stays (Point.universal_in f U)
  exact congrArg TrivSqZeroExt.snd
    (((m.move q).value_map (dualMap e) U.val hq a).symm.trans
      (Point.value_congr he U.val _ _ a))

def affineField : AffineField f where
  d := m.derivative
  natural U V h a := by
    let : Algebra ℂ Γ(X,V.val) := (AffineSmoothness.coefficientMap f V.val).toAlgebra
    let p := Point.universal f V
    have hp := Point.universal_in f V
    apply (Point.value_universal f V _).symm.trans
    rw [Point.value_res _ hp h,m.value_derivative]
    apply Eq.trans _ (Point.value_universal f V _)
    rw [m.value_derivative, Point.value_res]

def field : Fields f := m.affineField.field

theorem value_field (p : Point f R) (U : X.affineOpens) (h : p.In U.val)
    (a : Γ(X,U.val)) :
    p.value U.val h (act m.field U.val a) = ((m.move p).value U.val (m.stays h) a).snd := by
  rw [field,AffineField.act_field]
  exact m.value_derivative p U h a

end Motion
end NcCubic.Paper.Infinitesimal
