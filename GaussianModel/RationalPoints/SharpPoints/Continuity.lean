import GaussianModel.RationalPoints.SharpPoints.ContinuousPoints
import GaussianModel.RationalPoints.SharpPoints.HeightSemicontinuity

noncomputable section
namespace GaussianFoundations.Points.Flat
open Filter Topology Point
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']
  [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} (Λ : Flat c L') [c.C.toClass.HasScalars k] [Λ.emb.KeepsScalars k]
  {P : Point k L'} {Y : L'.Sub ι}

def Cont : Class L' := Λ.K.sep (fun Y => Tendsto (Λ.tr · Y) (comap Flow.Seq.lim (𝓝 1)) (𝓝 Y)) (by simp [tendsto_const_nhds])
  (fun _ _ h h' s t => by simpa [h, h'] using s.inf_nhds t) (fun f _ h t => by simpa [h, Function.comp_def] using ((Lin.Sub.continuous_map f).tendsto _).comp t)
  fun f _ h t => by simpa [h, Function.comp_def] using ((Lin.Sub.continuous_comap f).tendsto _).comp t

theorem C_le_cont : Λ.C ≤ Λ.Cont := fun _ _ _ h => ⟨Λ.C_le_K h, tendsto_const_nhds.congr fun z => (Λ.tr_const z h).symm⟩

instance : Λ.Cont.HasScalars k := .mono inferInstance Λ.C_le_cont

theorem cont_emb {A : L.Sub ι} (h : c.Alg A) : Λ.Cont (Λ.emb A) := ⟨Λ.K_emb h, by
  simpa [Λ.tr_emb _ h, Function.comp_def] using ((Λ.emb.continuous.comp (c.continuous_tr A)).tendsto 1).comp (tendsto_comap (f := Flow.Seq.lim))⟩

theorem continuous_of_cont (h : Λ.Cont (P line)) (b : Bdl (P line)) : Λ.Continuous P :=
  ⟨over_iff.2 ⟨h.1, b⟩, tendsto_cls_push Λ.dilates ((Z.continuous_exp.tendsto' 1 1 Z.exp_one).comp tendsto_comap) h.1 b h.2⟩

theorem continuous_emb {P : Point k L} (h : P.Over c.Alg) : Λ.Continuous (P.hom Λ.emb.toHom) :=
  Λ.continuous_of_cont (by simpa using Λ.cont_emb (h.mem line)) (by simpa [Λ.emb.bdl_iff] using h.bdl)

end GaussianFoundations.Points.Flat
