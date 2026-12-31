import GaussianModel.SteinbergForms.Definite.TestFunctions.JointFiniteness
import GaussianModel.SteinbergForms.Definite.TestFunctions.DeepLevel
import GaussianModel.SteinbergForms.Definite.TestFunctions.NormEnlargement

noncomputable section
namespace SteinbergForms.Definite
open Crossing Tests MeasureTheory Function
variable [Datum] {a : GaussianFoundations.Ideles.Place F → ℂ} {φ : (Full D)ˣ → ℂ} {U : Wide} {N : ℕ}

theorem Tests.proj_conj {h} (m : h ∈ U.group) (u) : realFactor.proj (LeafGroup.conj (Full.toAddr h) u) = realFactor.proj u := by
  obtain ⟨c, r, one, rfl⟩ := realFactor.exists_eq u
  suffices realFactor.proj (LeafGroup.conj (Full.toAddr h) c) = 1 by simp [U.real _ m, one, this]
  obtain ⟨g, rfl⟩ := G.toGc_surjective c
  simp only [LeafGroup.conj_toGc, realFactor_proj, ArchimedeanGroup.toReal_eq_one, Matrix.SpecialLinearGroup.mem_center_iff] at one ⊢
  refine fun w => (one w).imp fun z => .imp_right fun (e : _ = (realSplit D' lams w).mat g.1.1) => show _ = (realSplit D' lams w).mat (_ * g.1.1 * _) from ?_
  rw [map_mul, map_mul, ← e, ← (Matrix.scalar_commute z (.all z) _).eq, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

theorem Tests.isTest {e} {pos : N ≠ 0} (c : (cylinder U pos).Carries e) (int : U.P.full.Integral) (unit : ‖(N : ℚ_[U.p])‖ = 1) : IsTest U e := by
  have right {g} (u) (m : g ∈ core N U) (r : ∀ w, G.realPart g w ∈ Subgroup.center _) : e (u * Full.toGc g) = e u :=
    c.congr (mul_mem_cancel_right (mem_cylinder.2 m)) (by rw [map_mul, ← Full.toGc_toG, proj_toG, ArchimedeanGroup.ofD_eq_one.2 r, mul_one])
  refine ⟨c.1, c.isFinite, c.finite, c.symm, fun {h} u m => c.congr ?_ (Tests.proj_conj m u), c.twist,
    fun u s => right u (silent_le_core (mem_silent.2 s.2)) fun w => Subgroup.mem_center_iff.2 fun x => Subtype.ext (s.1 w x.1),
    (G.exists_level_subset (core_mem_nhds pos)).imp fun _ => .imp_right fun sub u g m => right u (sub m) (by simp [G.realPart_of_level m]),
    .of_forall fun _ _ _ _ _ i _ z => core_integral i (mem_cylinder.1 (c.support z)), fun z => core_iwahori (mem_cylinder.1 (c.support z)),
    fun u k => right u (sl_mem_core int unit k) fun w => Set.mem_of_eq_of_mem (((U.P.isAt_split _).apart_real w).symm.slAt_sl _) (Subgroup.one_mem _)⟩
  obtain ⟨g, rfl⟩ := Full.isOpenQuotientMap_toGc.surjective u
  rw [← toGc_conj, mem_cylinder, mem_cylinder]
  exact ⟨fun k => by simpa using conj_core (inv_mem m) k, conj_core m⟩

end SteinbergForms.Definite
