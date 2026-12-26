/- A-v66, prop:toric-poisson. Normality is unnecessary for the
construction, and the decomposable tensor already represents the
bracket on the singular scheme itself. -/
module
public import NcCubic.PaperToricAct
public import NcCubic.PaperToricPoisson

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory Geometry VectorFields

/-- Every integral complex scheme locally of finite type carrying a torus
action with an equivariantly identified dense open torus and of dimension
at least two has a nonzero algebraic Poisson bracket represented by a
nonzero section of the exterior square of its tangent sheaf. -/
def ToricStatement : Prop :=
  ∀ {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType f] {n : ℕ}, Toric.Data f n → 2 ≤ topologicalKrullDim X →
      HasPoisson f

theorem toric : ToricStatement := by
  intro X _ f _ n T hdim
  let : Nonempty T.U.val := T.nonempty
  have hn : 2 ≤ n := by
    have h := hdim.trans ((Point.dimension_le f T.U).trans T.dim_open)
    exact_mod_cast h
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  exact hasPoisson (T.independent i j hij) (T.poisson i j)

end NcCubic.Paper
