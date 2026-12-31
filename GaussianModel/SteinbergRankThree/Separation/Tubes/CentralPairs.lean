import GaussianModel.SteinbergRankThree.Separation.Tubes.RealGroupScalars
import GaussianModel.SteinbergRankThree.Separation.Tubes.Defs
import GaussianModel.SteinbergRankThree.Separation.Contacts.RegularValues
import GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.PairAction
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Twist
import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace SteinbergRankThree.Separation.Tubes
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable [Datum] {Z : Flow} (W : Weil Z)

def centre : Subgroup W.pairs := central.range.comap ((MonoidHom.snd _ _).comp W.pairs.subtype)

def translation : Gt →* W.pairs := ((MonoidHom.inr _ _).comp Gt.subtype).codRestrict _ fun g => Weil.one_mem_pairs.2 g.2

theorem commute_central (z) (h : Addrˣ) : Commute (central z) h := Units.ext (Algebra.commutes _ _)

variable {W}

theorem commute_translation (φ : centre W) (g) : Commute φ.1 (translation W g) := by
  obtain ⟨z, e : _ = φ.1.1.2⟩ := φ.2
  exact Subtype.ext (Prod.ext (Commute.one_right _) (show Commute φ.1.1.2 g.1 from e ▸ commute_central z _))

theorem scaling_app (φ : centre W) (ψ : Profile 𝔾) : (scaling φ.1.1).app ψ = Z.exp φ.1.1.1 • ψ := by
  obtain ⟨z, e : _ = φ.1.1.2⟩ := φ.2
  ext u
  have : (scaling φ.1.1).aut.symm u = u := Subtype.ext (show φ.1.1.2⁻¹⁻¹ * u.1 * φ.1.1.2⁻¹⁻¹⁻¹ = _ by
    rw [inv_inv, ← e, (commute_central z u.1).mul_inv_cancel])
  rw [Scaling.app_apply, this]; simp [(Z.exp_pos _).le]

variable {K : Lin} [Tensor K] [Complete K] {σ : Action Z K} (𝓜 : Model W σ) {T : Frame 𝓜.Fn 𝔾 𝓜.P}

theorem act_translation (g : 𝔾) (X : 𝓜.Fn.Sub Unit) : 𝓜.act (translation W g) X = 𝓜.v.act g X := 𝓜.act_translate rfl X

theorem act_centre (m : T ∈ 𝓜.v.frames) (φ : centre W) (g : 𝔾) (ψ) :
    𝓜.act φ (T.K (g • 𝓜.v.pt) ψ) = ((𝓜.sym φ).frame T).K (g • 𝓜.v.pt) (Z.exp φ.1.1.1 • ψ) := by
  rw [T.K_smul, 𝓜.act_K _ (𝓜.frames_eq ▸ m), scaling_app, Frame.K_smul]
  congr 1; ext; simp [Divisor.about_group_apply (G := 𝔾)]

theorem const_act (φ) {X : 𝓜.Fn.Sub Unit} : 𝓜.v.const X → 𝓜.v.const (𝓜.act φ X) := by
  rw [𝓜.const_eq, SitedFieldEmbedding.range_apply]
  rintro ⟨Y, rfl⟩
  simp [𝓜.act_const]

theorem mapsTo_slim_centre (φ : centre W) (V C) : Set.MapsTo (fun X => 𝓜.act φ X) (𝓜.v.slim V C) (𝓜.v.slim V C) := by
  rintro _ ⟨T, m, g, ψ, s, w, rfl⟩
  refine ⟨_, (𝓜.sym φ).mem m, g, _, (Divisor.tsupport_smul_subset ..).trans s, ?_, (act_centre 𝓜 m ..).symm⟩
  rw [(𝓜.sym φ).width_eq m, Divisor.peak_smul, max_eq_left (Z.exp_pos _).le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left w (Z.exp_pos _).le

theorem mapsTo_slim_translation (u V C) : Set.MapsTo (fun X => 𝓜.act (translation W u) X) (𝓜.v.slim V C) (𝓜.v.slim V C) := by
  rintro _ ⟨T, m, g, ψ, s, w, rfl⟩
  exact ⟨T, m, _, ψ, s, w, ((act_translation 𝓜 u _).trans (Surface.Var.act_K_smul _ g m ψ)).symm⟩

end SteinbergRankThree.Separation.Tubes
