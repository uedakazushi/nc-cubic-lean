/- The quotient operations glue to a Poisson bracket on the
structure sheaf. On the distinguished standard open the resulting
bracket is nonzero. -/
module
public import NcCubic.PaperCIDescend

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian.Solution
open AlgebraicGeometry CategoryTheory LowTwist Geometry MvPolynomial
open BracketDescent
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n : ℕ} {Z : Variety r n} (P : Solution Z)

theorem match_on {s t u : OpensIndex r} {V : Z.scheme.Opens}
    (hs : positiveBasicOpen u ≤ positiveBasicOpen s)
    (ht : positiveBasicOpen u ≤ positiveBasicOpen t)
    (vs : V ≤ U Z s) (vt : V ≤ U Z t) (hv : V = U Z u)
    (a b : Γ(Z.scheme,U Z s)) (c d : Γ(Z.scheme,U Z t))
    (ha : (Z.scheme.presheaf.map (homOfLE vs).op) a =
      (Z.scheme.presheaf.map (homOfLE vt).op) c)
    (hb : (Z.scheme.presheaf.map (homOfLE vs).op) b =
      (Z.scheme.presheaf.map (homOfLE vt).op) d) :
    (Z.scheme.presheaf.map (homOfLE vs).op) (P.descended s a b) =
      (Z.scheme.presheaf.map (homOfLE vt).op) (P.descended t c d) := by
  subst V
  rw [P.natural hs vs,P.natural ht vt,ha,hb]

def data : BasisPoissonData Z.scheme (U Z) where
  cover := cover Z
  bracket := P.descended
  overlap s t a b c d ha hb := by
    obtain ⟨u,hu⟩ := inter s t
    have he : U Z s ⊓ U Z t = U Z u := by
      unfold U
      rw [hu]
      rfl
    exact P.match_on (hu.le.trans inf_le_left) (hu.le.trans inf_le_right)
      inf_le_left inf_le_right he a b c d ha hb
  add_right s := operation_add_right _ _ _ (fun ha hb => P.congruent s ha hb)
    (HomogeneousSections.bracket_add_right P.q P.hom _ _)
  skew s := operation_skew _ _ _ (fun ha hb => P.congruent s ha hb)
    (HomogeneousSections.bracket_skew P.q P.hom P.skew _ _)
  self_eq_zero s := operation_self _ _ _ (fun ha hb => P.congruent s ha hb)
    (HomogeneousSections.bracket_self P.q P.hom P.skew _ _)
  leibniz s := operation_leibniz _ _ _ (fun ha hb => P.congruent s ha hb)
    (HomogeneousSections.bracket_leibniz P.q P.hom _ _)
  jacobi s := operation_jacobi _ _ _ (fun ha hb => P.congruent s ha hb)
    (HomogeneousSections.bracket_jacobi P.q P.hom P.skew P.poisson _ _)

theorem data_apply (s : OpensIndex r) (a b : Γ(Z.scheme,U Z s)) :
    P.data.glued.bracket (U Z s) a b = P.descended s a b := by
  have h := P.data.glued_restrict _ a b s le_rfl
  have hid : (homOfLE (le_rfl : U Z s ≤ U Z s)).op = 𝟙 (Opposite.op (U Z s)) :=
    Subsingleton.elim _ _
  rw [hid,CategoryTheory.Functor.map_id] at h
  exact h

theorem data_nonzero : ∃ (V : Z.scheme.Opens) (a b : Γ(Z.scheme,V)),
    P.data.glued.bracket V a b ≠ 0 := by
  let s : OpensIndex r := ⟨⟨1,Nat.one_pos⟩,X P.a,isHomogeneous_X ℂ P.a⟩
  let c (l : Idx r) : Γ(ProjectiveAmbient r,positiveBasicOpen s) :=
    homogeneousSectionsEquiv (isHomogeneous_X ℂ P.a)
      Nat.one_pos (ratio P.a l)
  refine ⟨U Z s,app Z s (c P.j),app Z s (c P.k),?_⟩
  rw [P.data_apply,P.descended_map]
  exact P.kernel_nonzero

end NcCubic.Paper.CIJacobian.Solution
