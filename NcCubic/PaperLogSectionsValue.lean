/- The section determined by homogeneous polynomials evaluates to
the very same contraction used for the exterior-power calculation. -/
module
public import NcCubic.PaperLogSectionsReader
public import NcCubic.PaperLogSectionsModel
public import NcCubic.PaperLogSectionsDet
public import NcCubic.PaperLogIndices

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory MvPolynomial BlockRank TrivSqZeroExt LowTwist
open LowTwist.Variety (Jet pair coeff)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k m p : ℕ}

def degrees (d : Unit ⊕ Fin p → ℕ) : Fin (p+1) → ℕ :=
  d ∘ (firstIndex p).symm

namespace Model
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (Y : Model k m 𝒜) (a : BlockIndex k m)
    (x : Space k m) (v : Fin p → Space k m)

variable {d : Unit ⊕ Fin p → ℕ} {g : Unit ⊕ Fin p → Poly k m}
    (hg : ∀ i, (g i).IsHomogeneous (d i)) (t : ℕ)

def tuple (i : Fin (p+1)) : 𝒜 (degrees d i) :=
  Y.polynomial (hg ((firstIndex p).symm i))

abbrev Represents (s : Γ(Atlas.bundle Y.proj p t,⊤)) : Prop :=
  Y.atlas.Represents Y.proj t (degrees d) (Y.tuple hg) s

theorem existsUnique (ht : ∑ i, d i = t) :
    ∃! s : Γ(Atlas.bundle Y.proj p t,⊤), Y.Represents hg t s := by
  apply Y.atlas.existsUnique_section
  exact ((firstIndex p).symm.sum_comp d).trans ht

def value (h : Y.Test a x v) (s : Γ(Atlas.bundle Y.proj p t,⊤)) : ℂ :=
  (affineComparison Y.proj p).atProbe (Y.atlas.affine a) h.probe
    (Y.atlas.inFrame a Y.proj t p s)

theorem evaluates (h : Y.Test a x v) {s : Γ(Atlas.bundle Y.proj p t,⊤)}
    (hs : Y.Represents hg t s) : Y.value a x v t h s = contracted g x v := by
  rw [value,Y.atlas.inFrame_eq a _ _ _ _ hs,Atlas.coefficient,localForm_probe,
    contracted_apply,← Matrix.det_reindex_self (firstIndex p)]
  apply congrArg Matrix.det
  ext i j
  induction j using Fin.cases with
  | zero =>
    have hzero : (firstIndex p).symm 0 = .inl () := (firstIndex p).symm_apply_apply (.inl ())
    simp only [matrix,Matrix.of_apply,Fin.cons_zero,Matrix.reindex_apply,Matrix.submatrix_apply,
      hzero,cons_left,differential_euler (hg _),tuple,Test.probe_ev]
    rfl
  | succ j =>
    have hsucc : (firstIndex p).symm j.succ = .inr j := (firstIndex p).symm_apply_apply (.inr j)
    simp only [matrix,Matrix.of_apply,Fin.cons_succ,Matrix.reindex_apply,Matrix.submatrix_apply,
      hsucc,cons_right,tuple,Test.probe_jet]

end Model

end NcCubic.Paper.Log.Sections
