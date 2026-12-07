import Submission.P2M.Context_d84c1a12ff83487eaff70e5889afafef
import Mathlib.Topology.Maps.Proper.Basic
                                         

open Topology Filter Set

theorem _root_.P2M_Sol_051c2eb6f48b45409e4b97c241abb6b9.solution {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : Y → Z) (g : X → Z)
    (hf : IsProperMap f) (hg : Continuous g) :
    IsProperMap (fun z : {z : X × Y // g z.1 = f z.2} => z.val.1) := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨continuous_fst.comp continuous_subtype_val, ?_⟩
  intro U x hx
  let v : {z : X × Y // g z.1 = f z.2} → Y := fun z => z.val.2
  have hfg : Tendsto (fun z : {z : X × Y // g z.1 = f z.2} => f (v z)) U
      (𝓝 (g x)) := by
    have h := hg.continuousAt.tendsto.comp hx
    exact h.congr (fun z => z.property)
  have hfm : Tendsto f (U.map v) (𝓝 (g x)) := hfg
  obtain ⟨y, hy, hUy⟩ := hf.ultrafilter_le_nhds_of_tendsto hfm
  refine ⟨⟨(x, y), hy.symm⟩, rfl, ?_⟩
  have hv : Tendsto v U (𝓝 y) := hUy
  have hpair : Tendsto (fun z : {z : X × Y // g z.1 = f z.2} => z.val) U
      (𝓝 (x, y)) := hx.prodMk_nhds hv
  exact (tendsto_subtype_rng.mpr hpair :
    Tendsto id U (𝓝 (⟨(x, y), hy.symm⟩ : {z : X × Y // g z.1 = f z.2})))

