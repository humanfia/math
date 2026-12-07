import Submission.P2M.Context_38eccb1836c4439fbdb78a2d2299dec2
import Submission.Theorems.Thm_Geometry_Equichordal_primitiveBoundaryHistoryModel_proper_drop
                                                                                  

open Geometry.Equichordal Set Metric Filter Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_420e5ea2c3d24b53b8103fed43842ae6.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
      (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z)))
    (P : ∀ n, PrimitiveBoundaryHistoryModel cfg D n)
    (e : ∀ n, (P n).carrier → (P (n + 1)).carrier)
    (hea : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (e n))
    (heo : ∀ n, IsOpenMap (e n))
    (heformula : ∀ n x, (P (n + 1)).history (e n x) =
      anchoredHistoryAppend (boundaryHistoryScale D) h n ((P n).history x)) :
    ∃ δ : ∀ n, (P (n + 1)).carrier → (P n).carrier,
      (∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (δ n)) ∧
      (∀ n, IsOpenMap (δ n)) ∧ (∀ n, IsProperMap (δ n)) ∧
      (∀ n x, (δ n ⁻¹' {x}).Finite) ∧ (∀ n, Surjective (δ n)) ∧
      (∀ n x, (P n).history (δ n x) = anchoredHistoryDrop n ((P (n + 1)).history x)) ∧
      (∀ n x, δ (n + 1) (e (n + 1) x) = e n (δ n x)) ∧
      (∀ n x, anchoredHistoryParameter ((P n).history (δ n x)) =
        anchoredHistoryParameter ((P (n + 1)).history x)) ∧
      (∀ n x (j : Fin (n + 1)), anchoredHistoryPhase ((P n).history (δ n x)) j =
        anchoredHistoryPhase ((P (n + 1)).history x) j.succ) ∧
      ∀ d : ∀ n, (P (n + 1)).carrier → (P n).carrier,
        (∀ n, Continuous (d n)) →
        (∀ n x, (P n).history (d n x) = anchoredHistoryDrop n ((P (n + 1)).history x)) → d = δ := by
  classical
  choose δ hδa hδo hδproper hδfinite hδsurj hδformula hδparameter hδphase hδgerm hδunique
    using fun n => primitiveBoundaryHistoryModel_proper_drop cfg D n (P n) (P (n + 1))
  have hraw (n : ℕ) (H : BoundaryAnchoredHistory D (n + 1)) :
      anchoredHistoryDrop (n + 1)
        (anchoredHistoryAppend (boundaryHistoryScale D) h (n + 1) H) =
      anchoredHistoryAppend (boundaryHistoryScale D) h n (anchoredHistoryDrop n H) := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    apply Subtype.ext
    funext j
    induction j using Fin.lastCases with
    | last => simp [anchoredHistoryDrop, anchoredHistoryAppend]
    | cast j => simp [anchoredHistoryDrop, anchoredHistoryAppend, ← Fin.castSucc_succ]
  refine ⟨δ, hδa, hδo, hδproper, hδfinite, hδsurj, hδformula, ?_,
    hδparameter, hδphase, ?_⟩
  · intro n x
    let u : (P (n + 1)).carrier → (P (n + 1)).carrier := δ (n + 1) ∘ e (n + 1)
    let v : (P (n + 1)).carrier → (P (n + 1)).carrier := e n ∘ δ n
    have hu : Continuous u := (hδa (n + 1)).continuous.comp (hea (n + 1)).continuous
    have hv : Continuous v := (hea n).continuous.comp (hδa n).continuous
    have huo : IsOpenMap u := (hδo (n + 1)).comp (heo (n + 1))
    have hvo : IsOpenMap v := (heo n).comp (hδo n)
    have hvalue : (P (n + 1)).history ∘ u = (P (n + 1)).history ∘ v := by
      funext z
      dsimp only [u, v, comp_apply]
      rw [hδformula, heformula, hraw, heformula, hδformula]
    apply (P (n + 1)).history_germs
    apply Prod.ext (congrFun hvalue x)
    change Filter.map ((P (n + 1)).history) (𝓝 (u x)) = Filter.map ((P (n + 1)).history) (𝓝 (v x))
    rw [← huo.map_nhds_eq hu.continuousAt, ← hvo.map_nhds_eq hv.continuousAt,
      Filter.map_map, Filter.map_map, hvalue]
  · intro d hdc hdf
    funext n
    exact hδunique n (d n) (hdc n) (hdf n)

