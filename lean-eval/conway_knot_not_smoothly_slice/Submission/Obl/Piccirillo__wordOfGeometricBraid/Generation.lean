import Submission.Obl.Piccirillo__wordOfGeometricBraid.ReferenceCrossing

namespace Submission.Obl.Piccirillo__wordOfGeometricBraid

open Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.Meridians
  (PathClass comparePaths forward_cancel backward_cancel reverse_trans compare_self path_induction_open)
open Set Function
open Submission.Lib.DiskMeridians
open scoped unitInterval

section
variable {X : Type*} [TopologicalSpace X] {b x y z : X}

/-- Cancelling the common access path corresponds to multiplying the two comparisons
in the order used by Mathlib's fundamental group. -/
theorem compare_chain (p q r : PathClass b x) :
    comparePaths q r * comparePaths p q = comparePaths p r := by
  rw [FundamentalGroup.mul_def]
  change FundamentalGroup.fromPath ((p.trans q.symm).trans (q.trans r.symm)) = _
  simp [comparePaths, backward_cancel]

theorem compare_transport (p q : PathClass b x) (γ : PathClass x y) :
    comparePaths (p.trans γ) (q.trans γ) = comparePaths p q := by
  simp [comparePaths, reverse_trans, forward_cancel]

theorem compare_compose (a : PathClass b x) (c : PathClass b y) (e : PathClass b z)
    (p : PathClass x y) (q : PathClass y z) :
    comparePaths (c.trans q) e * comparePaths (a.trans p) c =
      comparePaths (a.trans (p.trans q)) e := by
  rw [FundamentalGroup.mul_def]
  change FundamentalGroup.fromPath (((a.trans p).trans c.symm).trans ((c.trans q).trans e.symm)) = _
  simp [comparePaths, backward_cancel]

end

/-- A listing for which straight-line interpolation from the standard row is collision-free. -/
structure Listing {n : ℕ} (K : Conf n) where
  points : Fin n → ℂ
  adm : Admissible points
  covers : range points = (K.val : Set ℂ)

noncomputable def Listing.route {n : ℕ} {K : Conf n} (l : Listing K) :
    PathClass (standardConf n) K := .mk (access l.points l.adm l.covers)

private def row (n : ℕ) : Listing (standardConf n) where
  points := standardPoint
  adm := standard_admissible n
  covers := rfl

private theorem row_route (n : ℕ) : (row n).route = .refl (standardConf n) :=
  congrArg Path.Homotopic.Quotient.mk (access_standard n)

variable {n : ℕ}

/-- If the adjacent changes of route lie in a subgroup, so does the change
between any two admissible listings of the same configuration. -/
theorem change_listing (H : Subgroup (GeometricBraid (n+1)))
    (swaps : ∀ u hu (k : Fin n) h, exchange u hu k h ∈ H)
    {K : Conf (n+1)} (l m : Listing K) : comparePaths l.route m.route ∈ H := by
  classical
  let P (u : Fin (n+1) → ℂ) := ∀ (hu : Admissible u) (pu : range u = (K.val : Set ℂ)),
    comparePaths (.mk (access u hu pu)) m.route ∈ H
  have start : P m.points := by
    intro hu pu
    exact compare_self m.route ▸ H.one_mem
  have step (u) (hu : Admissible u) (k : Fin n) (h : (u k.castSucc).im ≠ (u k.succ).im)
      (ih : P (u ∘ adjacent k)) : P u := by
    intro _ pu
    let v := u ∘ adjacent k
    have pv : range v = (K.val : Set ℂ) := ((adjacent k).surjective.range_comp u).trans pu
    let q : PathClass (standardConf _) K := .mk (access v (hu.swap k h) pv)
    rw [← compare_chain _ q _]
    apply H.mul_mem (ih _ pv)
    exact exchange_at u hu pu k h ▸ swaps u hu k h
  let e := (Equiv.ofInjective l.points l.adm.injective).trans
    ((Set.equivOfEq (l.covers.trans m.covers.symm)).trans (Equiv.ofInjective m.points m.adm.injective).symm)
  have he : m.points ∘ e = l.points :=
    funext fun i => Equiv.apply_ofInjective_symm m.adm.injective _
  have hadm : Admissible (m.points ∘ e) := he ▸ l.adm
  have h := order_induction m.points m.adm P start step e hadm
  rw [he] at h
  exact h l.adm l.covers

/-- A chart lifts a small path to a continuous family of admissible listings.
Their two endpoint routes differ by traversal of the small path. -/
private theorem chart_routes {n : ℕ} {U : Set (Conf n)} (s : U → Fin n → ℂ)
    (cont : ∀ i, Continuous fun x => s x i)
    (lists : ∀ x, Admissible (s x) ∧ range (s x) = (x.val.val : Set ℂ))
    {x y : Conf n} (p : Path x y) (hp : range p ⊆ U) :
    ∃ (l : Listing x) (m : Listing y), l.route.trans (.mk p) = m.route := by
  let lift (t : I) : U := ⟨p t, hp (mem_range_self t)⟩
  have cl : Continuous lift := p.continuous.subtype_mk _
  let u := s ∘ lift
  have adm (t : I) : Admissible (u t) := (lists (lift t)).1
  have pts (t : I) : range (u t) = ((p t).val : Set ℂ) := (lists (lift t)).2
  have px : range (u 0) = (x.val : Set ℂ) := (pts 0).trans (by rw [p.source])
  have py : range (u 1) = (y.val : Set ℂ) := (pts 1).trans (by rw [p.target])
  exact ⟨⟨_, adm 0, px⟩, ⟨_, adm 1, py⟩, access_along p u (fun i => (cont i).comp cl)
    adm pts rfl rfl _ _ px py⟩

theorem generate_of_adjacent_changes (H : Subgroup (GeometricBraid (n+1)))
    (swaps : ∀ u hu (k : Fin n) h, exchange u hu k h ∈ H) (b : GeometricBraid (n+1)) : b ∈ H := by
  classical
  choose U center openU s cont lists using @access_neighborhood (n+1)
  let R {x y : Conf (n+1)} (p : PathClass x y) :=
    ∀ (l : Listing x) (m : Listing y), comparePaths (l.route.trans p) m.route ∈ H
  have rid (x) : R (.refl x) := by
    intro l m
    simpa using change_listing H swaps l m
  have comp {x y z : Conf (n+1)} {p : PathClass x y} {q : PathClass y z}
      (hp : R p) (hq : R q) : R (p.trans q) := by
    intro l m
    let a : U y := ⟨y, center y⟩
    let c : Listing y := ⟨s y a, (lists y a).1, (lists y a).2⟩
    rw [← compare_compose _ c.route _ p q]
    exact H.mul_mem (hq c m) (hp l c)
  have small {x y : Conf (n+1)} (p : Path x y) (k) (hp : range p ⊆ U k) : R (.mk p) := by
    obtain ⟨a, c, h⟩ := chart_routes (s k) (cont k) (lists k) p hp
    intro l m
    rw [← compare_chain _ c.route _]
    apply H.mul_mem (change_listing H swaps c m)
    rw [← h, compare_transport]
    exact change_listing H swaps l a
  obtain ⟨b⟩ := b
  induction b using Path.Homotopic.Quotient.ind with
  | mk p =>
    have h := path_induction_open U openU (fun x => ⟨x, center x⟩) (@R) rid (@comp) (@small) p
    have hr := h (row _) (row _)
    simpa [row_route, comparePaths, show (Path.Homotopic.Quotient.refl (standardConf (n+1))).symm =
      .refl _ from rfl] using hr

end Submission.Obl.Piccirillo__wordOfGeometricBraid
