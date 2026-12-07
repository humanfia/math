import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothOver

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z : Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.witness, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartTransport.lean:14-24, lib 73afa41051ce.
theorem ImmersionChart.witness (C : ImmersionChart q ρ d z) :
    ∃ (U : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen U ∧ z ∈ U ∧ InjOn d U ∧ MapsTo d U O ∧ IsOpen O ∧ d z ∈ O ∧
      InjOn q O ∧ q '' O = φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, x ∈ d '' U ↔ (φ (q x)).2 = 0) ∧
      (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
        (x ∈ d '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)) :=
  ⟨C.U, C.O, C.φ, C.open_U, C.mem_U, C.inj_d, C.mapsTo, C.open_O, C.mem_O,
    C.inj_q, C.source, C.smooth, C.smooth_symm, C.interior, C.boundary⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersionChart.congrOn, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartTransport.lean:26-45, lib 73afa41051ce.
/-- A chart depends only on the map on its parameter patch. -/
def ImmersionChart.congrOn (C : ImmersionChart q ρ d z) {e : C(Disk, Y)}
    (he : EqOn e d C.U) : ImmersionChart q ρ e z := by
  have him : e '' C.U = d '' C.U := image_congr he
  exact {
    U := C.U
    O := C.O
    φ := C.φ
    open_U := C.open_U
    mem_U := C.mem_U
    inj_d := fun x hx y hy hxy => C.inj_d hx hy ((he hx).symm.trans (hxy.trans (he hy)))
    mapsTo := fun x hx => (he hx).symm ▸ C.mapsTo hx
    open_O := C.open_O
    mem_O := (he C.mem_U).symm ▸ C.mem_O
    inj_q := C.inj_q
    source := C.source
    smooth := C.smooth
    smooth_symm := C.smooth_symm
    interior := fun hz x hx => him.symm ▸ C.interior hz x hx
    boundary := fun hz x hx => him.symm ▸ C.boundary hz x hx }

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersedCharts.of_locally_eq, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartTransport.lean:47-58, lib 73afa41051ce.
/-- Local equality with a charted, boundary-faithful map suffices for image charts. -/
theorem ImmersedCharts.of_locally_eq (hq : IsLocalHomeomorph q) (hρ : Continuous ρ)
    {e : C(Disk, Y)}
    (he : ∀ z, ∃ d : C(Disk, Y), ImmersedCharts q ρ d ∧
      (∀ w : Disk, ρ (q (d w)) = 0 ↔ ‖(w : ℂ)‖ = 1) ∧
      (e : Disk → Y) =ᶠ[𝓝 z] d) : ImmersedCharts q ρ e := by
  intro z
  obtain ⟨d, hd, hd0, heq⟩ := he z
  obtain ⟨N, hNsub, hN, hzN⟩ := mem_nhds_iff.mp heq
  obtain ⟨C⟩ := hd.nonempty_chart z
  obtain ⟨C', hC'N, _⟩ := C.exists_restrict hq hρ hd0 hN hzN
  exact (C'.congrOn (fun _ hw => hNsub (hC'N hw))).witness

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.ImmersedCharts.map_homeomorph, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ChartTransport.lean:60-132, lib 73afa41051ce.
/-- Ambient homeomorphisms with smooth local coordinate expressions transport
the smooth image charts, provided they preserve the prescribed zero level. -/
theorem ImmersedCharts.map_homeomorph (hd : ImmersedCharts q ρ d)
    (hq : IsLocalHomeomorph q) (h : Y ≃ₜ Y) (hs : SmoothOver q h)
    (hzero : ∀ x, ρ (q (h x)) = 0 ↔ ρ (q x) = 0) :
    ImmersedCharts q ρ ((h : C(Y, Y)).comp d) := by
  intro z
  obtain ⟨C⟩ := hd.nonempty_chart z
  obtain ⟨a, has, hza, haq⟩ := hs (d z)
  let b := hq.localInverseAt (h (d z))
  have hb : h (d z) ∈ b.target := hq.self_mem_localInverseAt_target
  have hn : C.O ∩ q ⁻¹' a.source ∩ h ⁻¹' b.target ∩ {x | q (h x) = a (q x)} ∈ 𝓝 (d z) :=
    inter_mem (inter_mem (inter_mem (C.open_O.mem_nhds C.mem_O)
      (hq.continuous.continuousAt.preimage_mem_nhds (a.open_source.mem_nhds hza)))
      (h.continuous.continuousAt.preimage_mem_nhds (b.open_target.mem_nhds hb))) haq
  obtain ⟨W, hWsub, hW, hzW⟩ := mem_nhds_iff.mp hn
  have hWC : W ⊆ C.O := fun _ hx => (hWsub hx).1.1.1
  have hWa : q '' W ⊆ a.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hWsub hx).1.1.2
  have hWh : MapsTo h W b.target := fun _ hx => (hWsub hx).1.2
  have hWeq : ∀ x ∈ W, q (h x) = a (q x) := fun _ hx => (hWsub hx).2
  let C' := C.restrictAmbient hq hW hzW hWC
  let A := a.restrOpen (q '' W) (hq.isOpenMap W hW)
  have hAs : A.source = q '' W := inter_eq_right.mpr hWa
  have hAt : A.target = q '' (h '' W) := by
    rw [← A.image_source_eq_target, hAs]
    ext v
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hv⟩
      exact ⟨h x, ⟨x, hx, rfl⟩, (hWeq x hx).trans hv⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hv⟩
      exact ⟨q x, ⟨x, hx, rfl⟩, (hWeq x hx).symm.trans hv⟩
  have hmatch : A.symm.target = C'.φ.source := hAs.trans C'.source
  let ψ := A.symm.trans' C'.φ hmatch
  have hψs : IsSmoothChart ψ :=
    ((has.restrOpen _ (hq.isOpenMap W hW)).symm).trans' ⟨C'.smooth, C'.smooth_symm⟩ hmatch
  have hψ (x : Y) (hx : x ∈ W) : ψ (q (h x)) = C'.φ (q x) := by
    change C'.φ (A.symm (q (h x))) = C'.φ (q x)
    rw [hWeq x hx]
    exact congrArg C'.φ (A.left_inv (hAs.symm ▸ (show q x ∈ q '' W from ⟨x, hx, rfl⟩)))
  let D := (h : C(Y, Y)).comp d
  have him (x : Y) : h x ∈ D '' C'.U ↔ x ∈ d '' C'.U := by
    constructor
    · rintro ⟨v, hv, hvx⟩
      exact ⟨v, hv, h.injective hvx⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
  let Cnew : ImmersionChart q ρ D z := {
    U := C'.U
    O := h '' W
    φ := ψ
    open_U := C'.open_U
    mem_U := C'.mem_U
    inj_d := fun x hx y hy hxy => C'.inj_d hx hy (h.injective hxy)
    mapsTo := fun x hx => ⟨d x, C'.mapsTo hx, rfl⟩
    open_O := h.isOpenMap W hW
    mem_O := ⟨d z, hzW, rfl⟩
    inj_q := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ heq
      exact hq.injOn_localInverseAt_target (hWh hx) (hWh hy) heq
    source := hAt.symm
    smooth := hψs.1
    smooth_symm := hψs.2
    interior := by
      rintro hz _ ⟨x, hx, rfl⟩
      rw [hψ x hx, him]
      exact C'.interior hz x hx
    boundary := by
      rintro hz _ ⟨x, hx, rfl⟩
      rw [hψ x hx, him]
      exact ⟨(C'.boundary hz x hx).1, (hzero x).trans (C'.boundary hz x hx).2⟩ }
  exact Cnew.witness

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
