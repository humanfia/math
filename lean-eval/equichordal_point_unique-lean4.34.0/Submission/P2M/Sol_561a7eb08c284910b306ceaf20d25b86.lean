import Submission.P2M.Context_aecdec6995484ae7a8ab8fb6fe6367bc
import Mathlib.Topology.Maps.OpenQuotient
                                         

open Topology Function Set

theorem _root_.P2M_Sol_561a7eb08c284910b306ceaf20d25b86.solution {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X → Y) (q : X → Z) (hp : IsOpenQuotientMap p)
    (hq : Continuous q) (hqopen : IsOpenMap q)
    (hker : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : Y → Z, IsOpenEmbedding e ∧ e ∘ p = q ∧
      range e = range q ∧ ∀ d : Y → Z, d ∘ p = q → d = e := by
  classical
  obtain ⟨r, hr⟩ := hp.surjective.hasRightInverse
  let e : Y → Z := q ∘ r
  have he : e ∘ p = q := by
    funext x
    exact (hker (r (p x)) x).mp (hr (p x))
  have hecont : Continuous e := hp.isQuotientMap.continuous_iff.mpr (he.symm ▸ hq)
  have heopen : IsOpenMap e := hp.isOpenMap_iff.mpr (he.symm ▸ hqopen)
  have heinj : Injective e := by
    intro y z hyz
    have h := (hker (r y) (r z)).mpr hyz
    exact (hr y).symm.trans (h.trans (hr z))
  refine ⟨e, .of_continuous_injective_isOpenMap hecont heinj heopen, he, ?_, ?_⟩
  · calc
      range e = e '' range p := by rw [hp.surjective.range_eq, image_univ]
      _ = range (e ∘ p) := (range_comp e p).symm
      _ = range q := congrArg range he
  · intro d hd
    funext y
    obtain ⟨x, rfl⟩ := hp.surjective y
    exact (congrFun hd x).trans (congrFun he x).symm

