/- Homogeneous coordinates as actual points of Proj. We use the largest
homogeneous ideal in the evaluation kernel, both on projective space and
on the closed subscheme cut out by the cubic. -/
module
public import NcCubic.PaperFamilyHypersurface
public import Mathlib.RingTheory.GradedAlgebra.Radical

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open Stacks.HomogeneousIdeal (quotientMk quotientGrading)
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

section
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (r : A →+* ℂ) (hr : ∃ a ∈ 𝒜 1, r a ≠ 0)

def project (hr : ∃ a ∈ 𝒜 1, r a ≠ 0) : ProjectiveSpectrum 𝒜 where
  asHomogeneousIdeal := (RingHom.ker r).homogeneousCore 𝒜
  isPrime := (RingHom.ker_isPrime r).homogeneousCore
  not_irrelevant_le h := by
    obtain ⟨a,ha,hne⟩ := hr
    exact hne (Ideal.toIdeal_homogeneousCore_le 𝒜 (RingHom.ker r)
      (h (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos ha)))

theorem mem_project {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) :
    a ∈ (project 𝒜 r hr).asHomogeneousIdeal ↔ r a = 0 :=
  ⟨fun h => Ideal.toIdeal_homogeneousCore_le 𝒜 (RingHom.ker r) h,
    fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,ha⟩ h⟩

end

variable {N : ℕ} (F : Equation N ℂ) (x : Fin N → ℂ) (hx : x ≠ 0) (h : eval x F.form = 0)

theorem exists_ne (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! h
  exact hx (funext h)

def ambientPoint (hx : x ≠ 0) : ProjectiveSpectrum (homogeneousSubmodule (Fin N) ℂ) :=
  project (homogeneousSubmodule (Fin N) ℂ) (eval x) (by
    obtain ⟨i,hi⟩ := exists_ne x hx
    exact ⟨X i,(mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X _ _),by simpa using hi⟩)

theorem mem_ambientPoint {d : ℕ} {p : Form N ℂ} (hp : p.IsHomogeneous d) :
    p ∈ (ambientPoint x hx).asHomogeneousIdeal ↔ eval x p = 0 :=
  mem_project _ _ _ ((mem_homogeneousSubmodule d _).mpr hp)

def evaluate (h : eval x F.form = 0) : Form N ℂ ⧸ F.coneIdeal.toIdeal →+* ℂ :=
  Ideal.Quotient.lift _ (eval x) (by
    change Ideal.span {F.form} ≤ RingHom.ker (eval x)
    exact (Ideal.span_singleton_le_iff_mem _).mpr h)

theorem evaluate_mk (p : Form N ℂ) :
    evaluate F x h (Ideal.Quotient.mk _ p) = eval x p := rfl

def point (hx : x ≠ 0) (h : eval x F.form = 0) : F.hypersurface :=
  project (quotientGrading F.coneIdeal) (evaluate F x h) (by
    obtain ⟨i,hi⟩ := exists_ne x hx
    exact ⟨F.coordinate i,F.coordinate_degree i,by
      change eval x (X i) ≠ 0
      simpa using hi⟩)

theorem mem_point {d : ℕ} {p : Form N ℂ} (hp : p.IsHomogeneous d) :
    Ideal.Quotient.mk F.coneIdeal.toIdeal p ∈ (point F x hx h).asHomogeneousIdeal ↔ eval x p = 0 :=
  mem_project (quotientGrading F.coneIdeal) (evaluate F x h) _
    (GradedRingHom.map_mem (quotientMk F.coneIdeal) ((mem_homogeneousSubmodule d _).mpr hp))

theorem point_standardOpen (i : Fin N) : point F x hx h ∈ F.standardOpen i ↔ x i ≠ 0 := by
  rw [Equation.standardOpen,Proj.mem_basicOpen,Equation.coordinate,
    mem_point _ _ _ _ (isHomogeneous_X _ _),eval_X]

theorem embedding_point :
    embedding F.form F.homogeneous (point F x hx h) = ambientPoint x hx := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d p hp
  have hp' := (mem_homogeneousSubmodule d _).mp hp
  exact (mem_point F x hx h hp').trans (mem_ambientPoint x hx hp').symm

end NcCubic.Paper.LinearAction
