import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.MiddleBand
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.TrimBetweenLevels
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.CapLevelRims

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Metric
open Schoenflies (Plane poly IsArcBetween IsPolygonal)
open MeridianBall (triangle)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

/-- A polygonal subarc of the parameter disk strictly between two cap
sections except at its two endpoints. -/
structure CapCrossing (A : Set Plane) (H : Plane → ℝ) (l r : ℝ) where
  carrier : Set Plane
  left : Plane
  right : Plane
  inside : carrier ⊆ A
  polygonal : IsPolygonal carrier
  arc : IsArcBetween carrier left right
  left_height : H left = l
  right_height : H right = r
  between : ∀ z ∈ carrier, z ≠ left → z ≠ right → H z ∈ Ioo l r

/-- Every open interval of parallel strips contains a proper polygonal
crossing of the cap cuts on the same marked disk. -/
theorem crossing_in_strip (p : AffineBasis (Fin 3) ℝ Plane)
    (F : C(triangle p,Plane)) (fix : ∀ x : triangle p, x.val ∈ frontier (triangle p) → F x = x.val)
    (H : C(Plane,ℝ)) {l r lo hi : ℝ} (lr : l < r) (pos : 0 < lo) (bound : hi < 1)
    (bottom : ∀ z ∈ frontier (triangle p), H z ≤ l)
    (top : ∀ x : triangle p, F x ∈ middleFibers p lo hi → r ≤ H x.val)
    {u v : ℝ} (lu : lo ≤ u) (uv : u < v) (vh : v ≤ hi) :
    ∃ C : CapCrossing (triangle p) H l r, ∀ x : triangle p, x.val ∈ C.carrier →
      p.coord 2 (F x) ∈ Ioo u v := by
  let c : unitInterval := ⟨(u+v)/2,⟨by linarith,by linarith⟩⟩
  let ε := (v-u)/2
  have hc : c.val < 1 := by dsimp [c]; linarith
  have ep : 0 < ε := half_pos (sub_pos.mpr uv)
  have lower : lo ≤ c.val-ε := by dsimp [c,ε]; linarith
  have upper : c.val+ε ≤ hi := by dsimp [c,ε]; linarith
  obtain ⟨w,ne,first,last,sub,band,arc,x,contains,mid⟩ :=
    crosscut_reaches_middle p F fix c hc ep lower upper
  obtain ⟨S,a,b,small,finite,cut,atA,atB,between⟩ := trim_polygonal_crossing arc ⟨w,rfl⟩
    H.continuous.continuousOn lr (bottom _ (triangleSquare_boundary p (0,c) (Or.inl rfl)))
    ⟨x.val,contains,top x mid⟩
  refine ⟨⟨S,a,b,small.trans sub,finite,cut,atA,atB,between⟩,fun z hz => ?_⟩
  have close := abs_lt.mp (band z (small hz))
  dsimp [c,ε] at close
  constructor <;> linarith [close.1,close.2]

/-- Choose crossings in disjoint strips which start on the very same
polygonal rim and end on the very same polygonal rim. All crossings lie
on one parameter disk, irrespective of how many times it hits the caps. -/
theorem two_crossings_on_same_rims {A : Set Plane} {H : Plane → ℝ} {l r lo hi : ℝ}
    (ordered : lo < hi) (σ : A → ℝ)
    (cross : ∀ u v : ℝ, lo ≤ u → u < v → v ≤ hi →
      ∃ C : CapCrossing A H l r, ∀ x : A, x.val ∈ C.carrier → σ x ∈ Ioo u v)
    (L R : Finset PolygonalCircle)
    (left : ∀ x ∈ A, H x = l → ∃ j ∈ L, x ∈ j.carrier)
    (right : ∀ x ∈ A, H x = r → ∃ j ∈ R, x ∈ j.carrier) :
    ∃ J ∈ L, ∃ K ∈ R, ∃ (C D : CapCrossing A H l r) (s : ℝ),
      C.left ∈ J.carrier ∧ D.left ∈ J.carrier ∧ C.right ∈ K.carrier ∧ D.right ∈ K.carrier ∧
      (∀ x : A, x.val ∈ C.carrier → σ x < s) ∧
      (∀ x : A, x.val ∈ D.carrier → s < σ x) := by
  classical
  obtain ⟨u,mono,lim,_⟩ := exists_seq_strictMono_tendsto' ordered
  choose C band using fun n : ℕ => cross (u n) (u (n+1)) (lim n).1.le (mono (Nat.lt_succ_self n)) (lim _).2.le
  have leftChoice (n : ℕ) : ∃ j : L, (C n).left ∈ j.val.carrier := by
    obtain ⟨j,hj,mem⟩ := left _ ((C n).inside (C n).arc.left_mem) (C n).left_height
    exact ⟨⟨j,hj⟩,mem⟩
  have rightChoice (n : ℕ) : ∃ j : R, (C n).right ∈ j.val.carrier := by
    obtain ⟨j,hj,mem⟩ := right _ ((C n).inside (C n).arc.right_mem) (C n).right_height
    exact ⟨⟨j,hj⟩,mem⟩
  choose j jm using leftChoice
  choose k km using rightChoice
  let marks (n : ℕ) : L × R := (j n,k n)
  obtain ⟨a,b,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite marks
  have pair : ∃ a b : ℕ, a < b ∧ marks a = marks b :=
    ne.lt_or_gt.elim (fun lt => ⟨a,b,lt,same⟩) (fun lt => ⟨b,a,lt,same.symm⟩)
  obtain ⟨a,b,ab,same⟩ := pair
  have ej : j a = j b := congrArg Prod.fst same
  have ek : k a = k b := congrArg Prod.snd same
  exact ⟨(j a).val,(j a).property,(k a).val,(k a).property,C a,C b,u (a+1),
    jm a,ej ▸ jm b,km a,ek ▸ km b,fun x hx => (band a x hx).2,
    fun x hx => (mono.monotone (Nat.succ_le_of_lt ab)).trans_lt (band b x hx).1⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
