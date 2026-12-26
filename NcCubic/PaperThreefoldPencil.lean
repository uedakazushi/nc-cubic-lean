/- The first integral is the ordinary projective pair [u₁ : u₂] on
its whole domain. The weighted quotient has no weight-three coordinate
after imposing F = 0 in the one-block example. -/
module
public import NcCubic.PaperThreefoldEquation

@[expose] public noncomputable section
namespace NcCubic.Paper.Threefold
open MvPolynomial BlockRank Fibres Log

abbrev Line := Projectivization ℂ (Fin 2 → ℂ)

def passive (z : Values 0 2) (i : Fin 2) := z (.inl i)

theorem passive_injective : Function.Injective passive := by
  intro z w h
  funext i
  rcases i with i|i
  · exact congrFun h i
  · exact Fin.elim0 i

theorem passive_ne {z : Values 0 2} (hz : z ≠ 0) : passive z ≠ 0 :=
  fun h => hz (passive_injective h)

theorem passive_scale (a : ℂ) (z : Values 0 2) : passive (scale a z) = a • passive z := by
  funext j
  simp [passive,scale,weight]

def linePoint : WeightedSpace 0 2 → Line :=
  Quotient.lift (fun z : {z : Values 0 2 // z ≠ 0} =>
    Projectivization.mk ℂ (passive z.val) (passive_ne z.property)) (by
    rintro x y ⟨a,_,ha⟩
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨a,(passive_scale a y.val).symm.trans (congrArg passive ha)⟩)

theorem line_bijective : Function.Bijective linePoint := by
  constructor
  · intro x y
    induction x using point_induction with
    | h x hx =>
      induction y using point_induction with
      | h y hy =>
        intro h
        obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ (passive_ne hx)
          (passive_ne hy)).mp h
        refine (point_eq hx hy).mpr ⟨a,?_,passive_injective ((passive_scale a y).trans ha)⟩
        exact fun hz => passive_ne hx (by rw [← ha,hz,zero_smul])
  · intro y
    induction y using Projectivization.ind with
    | h z hz =>
      let v : Values 0 2 := Sum.elim z Fin.elim0
      have hv : v ≠ 0 := fun he => hz (congrArg passive he)
      exact ⟨point v hv,rfl⟩

def pair (x : Space 1 2) (j : Fin 2) := x (.inr j)
def pencil := projectiveMap (truncated potentials) (weight_truncated planes.1)

theorem passive_pair (x : Space 1 2) : passive (values (truncated potentials) x) = pair x := by
  funext j
  exact eval_X _

theorem pencil_none (x : Space 1 2) (hx : x ≠ 0) :
    pencil (Projectivization.mk ℂ x hx) = none ↔ pair x = 0 := by
  change partialPoint (values (truncated potentials) x) = none ↔ _
  rw [partialPoint_eq_none,← passive_pair]
  exact passive_injective.eq_iff.symm

theorem pencil_pair (x : Space 1 2) (hx : x ≠ 0) (hu : pair x ≠ 0) :
    (pencil (Projectivization.mk ℂ x hx)).map linePoint =
      some (Projectivization.mk ℂ (pair x) hu) := by
  have hv : values (truncated potentials) x ≠ 0 := fun he =>
    hu ((passive_pair x).symm.trans (congrArg passive he))
  change (partialPoint (values (truncated potentials) x)).map linePoint = _
  rw [partialPoint_of_ne hv,Option.map_some]
  apply congrArg some
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ (passive_ne hv) hu).mpr
    ⟨1,(one_smul ℂ _).trans (passive_pair x).symm⟩

end NcCubic.Paper.Threefold
