/- The ordinary ideal-power condition on a twist in the standard frames. -/
module
public import NcCubic.LiftingProjective
public import NcCubic.Geometry.HypersurfaceSection

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open CategoryTheory AlgebraicGeometry Opposite MvPolynomial Geometry
open ProjectiveCoordinateDerivatives HypersurfaceSection
open Stacks.AlgebraicGeometry.ProjTrivialization Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {n : ℕ} (d : ℕ) (j : Fin (n+1)) {U V : (P n).Opens}

abbrev line (n d : ℕ) : (P n).Modules := twist n (d : ℤ)

structure Frames (M : (P n).Modules) where
  elem : ∀ {U : (P n).Opens}, U ≤ coordinateOpen j → Γ(M,U)
  basis : ∀ {U : (P n).Opens} (h : U ≤ coordinateOpen j),
    Function.Bijective (fun r : Γ(P n,U) => r • elem h)
  restrict : ∀ {U V : (P n).Opens} (h : U ≤ coordinateOpen j) (i : V ≤ U),
    M.presheaf.map (homOfLE i).op (elem h) = elem (i.trans h)

def frames : Frames j (line n d) := by
  have e : line n d = twist n ((d : ℤ) * ((1 : ℕ) : ℤ)) := by
    rw [Nat.cast_one,mul_one]
  rw [e]
  exact {
    elem := fun h => powSection (polyGrading ℂ n) (isHomogeneous_X ℂ j) d h
    basis := fun h => bijective_smul_powSection (polyGrading ℂ n) (isHomogeneous_X ℂ j) d h
    restrict := fun _ _ => rfl }

def generator (h : U ≤ coordinateOpen j) : Γ(line n d,U) :=
  (frames d j).elem h

def coeff (h : U ≤ coordinateOpen j) : Γ(line n d,U) ≃ₗ[Γ(P n,U)] Γ(P n,U) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (generator d j h))
    ((frames d j).basis h)).symm

theorem express (h : U ≤ coordinateOpen j) (s : Γ(line n d,U)) :
    coeff d j h s • generator d j h = s :=
  (coeff d j h).symm_apply_apply s

theorem coeff_generator (h : U ≤ coordinateOpen j) (r : Γ(P n,U)) :
    coeff d j h (r • generator d j h) = r := (coeff d j h).apply_symm_apply r

theorem generator_res (h : U ≤ coordinateOpen j) (i : V ≤ U) :
    (line n d).presheaf.map (homOfLE i).op (generator d j h) =
      generator d j (i.trans h) := (frames d j).restrict h i

theorem coeff_res (h : U ≤ coordinateOpen j) (i : V ≤ U) (s : Γ(line n d,U)) :
    coeff d j (i.trans h) ((line n d).presheaf.map (homOfLE i).op s) =
      res i (coeff d j h s) := by
  conv_lhs => rw [← express d j h s]
  rw [Scheme.Modules.map_smul,generator_res,coeff_generator]
  rfl

def loc (s : Γ(line n d,⊤)) : Γ(P n,coordinateOpen j) :=
  coeff d j le_rfl ((line n d).presheaf.map (homOfLE le_top).op s)

theorem loc_res (h : U ≤ coordinateOpen j) (s : Γ(line n d,⊤)) :
    res h (loc d j s) = coeff d j h ((line n d).presheaf.map (homOfLE le_top).op s) := by
  unfold loc
  rw [← coeff_res,← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem loc_add (a b : Γ(line n d,⊤)) :
    loc d j (a+b) = loc d j a + loc d j b := by simp [loc]

theorem loc_sub (a b : Γ(line n d,⊤)) :
    loc d j (a-b) = loc d j a - loc d j b := by simp [loc]

theorem loc_smul (a : Γ(P n,⊤)) (b : Γ(line n d,⊤)) :
    loc d j (a • b) = atOpen (coordinateOpen j) a * loc d j b := by
  unfold loc
  rw [Scheme.Modules.map_smul,map_smul,smul_eq_mul]
  rfl

end NcCubic.Paper.Lifting
