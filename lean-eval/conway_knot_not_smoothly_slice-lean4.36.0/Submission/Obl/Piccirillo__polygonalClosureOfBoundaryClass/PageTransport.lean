import Submission.Lib.ClosedBraidTrace
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.ConfigurationTransport
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.FreeLoops

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open LeanEval.KnotTheory Set Function
open Lib.DiskMeridians Lib.ClosedBraidTrace Lib.RibbonBoundary

variable {n : ℕ} {K L : Conf n} {p : Path K K} {q : Path L L}

private noncomputable def moveStrand (f : C(R3,R3)) (hf : Injective f)
    (h : ∀ t, MapsTo f (page p t) (page q t)) (s : Strand p) : Strand q where
  track := f.comp s.track
  onPage t k := h t (s.onPage t k)
  turns := s.turns
  positive := s.positive
  periodic := s.periodic.comp f
  firstReturn j hj hl e := s.firstReturn j hj hl (hf e)

/-- The same ambient endpoint transports every primitive orbit in positive
base angle. Its inverse accounts for every target starting sheet. -/
theorem linkIsotopic_of_page_image (H : TopAmbientIsotopy)
    (h : ∀ t, H.H 1 '' page p t = page q t) : LinkIsotopic (component p) (component q) := by
  let f : C(R3,R3) := ⟨H.H 1, H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let g : C(R3,R3) := ⟨H.Hinv 1, H.continuous_inv.comp (continuous_const.prodMk continuous_id)⟩
  have left : LeftInverse g f := H.inv_left 1
  have right : LeftInverse f g := H.inv_right 1
  have hf (t) : MapsTo f (page p t) (page q t) := by
    intro x hx
    rw [← h t]
    exact mem_image_of_mem _ hx
  have hg (t) : MapsTo g (page q t) (page p t) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (h t).symm ▸ hy
    change g (f x) ∈ page p t
    rwa [left x]
  refine ⟨H, fun s => ⟨moveStrand f left.injective hf s, OrderIso.refl ℝ, fun _ => rfl,
    fun _ => rfl⟩, fun v => ?_⟩
  exact ⟨moveStrand g right.injective hg v, OrderIso.refl ℝ, fun _ => rfl, fun t => right _⟩

theorem linkIsotopic_of_marked_loops (a : Path (standardConf n) K) (b : Path (standardConf n) L)
    (hp : InDisk p) (hq : InDisk q)
    (h : loopValue ((a.trans p).trans a.symm) = loopValue ((b.trans q).trans b.symm)) :
    LinkIsotopic (component p) (component q) := by
  obtain ⟨G⟩ := (free_of_loopValue a p _ h).trans (free_conjugate b q)
  have bound {M : Conf n} {r : Path M M} (hr : InDisk r) (z : Circle) :
      ∀ w ∈ ((onCircle r z).val : Set ℂ), ‖w‖ ≤ 1 := by
    obtain ⟨u,rfl⟩ := phaseCircle_surjective z
    rw [onCircle_apply]
    exact fun w hw => (hr u w hw).le
  have start (z : Circle) : G.toContinuousMap (0,z) = onCircle p z := G.map_zero_left z
  have finish (z : Circle) : G.toContinuousMap (1,z) = onCircle q z := G.map_one_left z
  obtain ⟨H,hH⟩ := ambient_of_configuration_homotopy G.toContinuousMap
    (fun z => by rw [start]; exact bound hp z) (fun z => by rw [finish]; exact bound hq z)
  apply linkIsotopic_of_page_image H
  intro t
  have eq := hH (phaseCircle t)
  rw [start, finish, onCircle_apply, onCircle_apply, coe_phaseCircle] at eq
  exact eq

end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
