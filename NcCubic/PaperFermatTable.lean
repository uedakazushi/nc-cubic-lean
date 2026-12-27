/- A-v66, comparison table following the component theorem.
Both stack columns refer to the actual fppf quotients. -/
module
public import NcCubic.PaperFermatShapeTable
public import NcCubic.PaperFermatRankTable
public import NcCubic.PaperFermatStack
public import NcCubic.PaperRelativeCount

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Table
open AlgebraicGeometry Symmetry ProjectiveAut StackQuotient RelativePGL
attribute [local instance] Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Dimension, four rank columns, scheme total, fixed stack total, relative stack total. -/
def comparison (N : ℕ) :=
  (N-2) :: (schemeRow N ++ [Nat.card (Shapes N),N/3])

private theorem combine (l : List ℕ) :
    l.map comparison =
      List.zipWith (fun n p => (n-2) :: (p.1 ++ [p.2,n/3])) l
        ((l.map schemeRow).zip (l.map fun n => Nat.card (Shapes n))) := by
  induction l with
  | nil => rfl
  | cons n l ih => exact congrArg (List.cons (comparison n)) ih

theorem full_rows :
    [5,6,7,8,9,10,11,12].map comparison =
      [[3,1,0,0,0,1,1,1],[4,1,10,0,0,11,2,2],[5,1,35,0,0,36,2,2],
       [6,1,91,0,0,92,3,2],[7,1,210,280,0,491,4,3],[8,1,456,2100,0,2557,5,3],
       [9,1,957,10395,0,11353,6,3],[10,1,1969,42735,15400,60105,9,4]] := by
  rw [combine,rows,shape_rows]
  rfl

variable {n : ℕ} (hn : 3 ≤ n) {C D : BigFppfSite.{0}}
    (H : Suitable C (presentation (equation (n+2)) (Nat.succ_pos (n+1))))
    (s : Supports D (Nat.succ_pos (n+1)))

include hn in
theorem stack_counts :
    Nat.card (irreducibleComponents H.points) = Nat.card (Shapes (n+2)) ∧
    Nat.card (irreducibleComponents s.pair.points) = (n+2)/3 ∧
    Nat.card (irreducibleComponents ↥(Symmetry.nonzero (N := n+2) (by omega)
      (H.atlas : PrimeSpectrum (Fixed (n+2)) → H.points))) = Nat.card (Shapes (n+2)) ∧
    Nat.card (irreducibleComponents s.punctured) = (n+2)/3 := by
  obtain ⟨_,_,_,_,_,hq⟩ := fermatStack n hn
  obtain ⟨_,_,_,_,_,hc,_,hp⟩ := hq C H
  obtain ⟨h,h'⟩ := s.cardinalities (by omega)
  exact ⟨hc,h,hp.trans hc,h'⟩

include hn in
theorem interpret :
    comparison (n+2) =
      [n,Nat.card {Z : Component n // rank hn Z = 2},Nat.card {Z : Component n // rank hn Z = 4},
         Nat.card {Z : Component n // rank hn Z = 6},Nat.card {Z : Component n // rank hn Z = 8},
         Nat.card (Component n),Nat.card (irreducibleComponents H.points),
         Nat.card (irreducibleComponents s.pair.points)] := by
  obtain ⟨h,h',_⟩ := stack_counts hn H s
  rw [comparison,h,h',scheme_interpret hn,Nat.add_sub_cancel]
  rfl

include hn in
theorem realizable :
    ∃ (C : BigFppfSite.{0})
      (H : Suitable C (presentation (equation (n+2)) (Nat.succ_pos (n+1))))
      (s : Supports C (Nat.succ_pos (n+1))),
      comparison (n+2) =
        [n,Nat.card {Z : Component n // rank hn Z = 2},Nat.card {Z : Component n // rank hn Z = 4},
           Nat.card {Z : Component n // rank hn Z = 6},Nat.card {Z : Component n // rank hn Z = 8},
           Nat.card (Component n),Nat.card (irreducibleComponents H.points),
           Nat.card (irreducibleComponents s.pair.points)] := by
  obtain ⟨C,t,s,-⟩ := exists_common (Nat.succ_pos (n+1)) ∅
  exact ⟨C,t.fixed _,s,interpret hn (t.fixed _) s⟩

end NcCubic.Paper.Fermat.Table
