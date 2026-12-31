import Reciprocity.FontaineMazur.Local.WeilGroups.ArchimedeanChart
import Reciprocity.FontaineMazur.Local.WeilGroups.TraceRelations

open MeasureTheory Set FontaineMazurTheory.Local.Groups

namespace FontaineMazurTheory.Local.Tower.HasMoments

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
  {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {T : Tower K Ω G} {ι J : Type} [Fintype J]
  {ψ : K → Circle} {t : ι → K → ℂ} {P : J → ι → Multiset (ℤ × ℝ)} (hP : T.HasMoments ψ t P) (hT : T.CarriesInfinity)
include hP hT

theorem ae_exists_chart : ∀ᵐ v, 0 < T.archMass v →
    ∃ h τ, T.IsComplexChart v (ψ ·) h ∧ ∀ i z, t i (h z).sheet = parameterTrace (P τ i) z := by
  filter_upwards [hT.ae_isRealPlace, T.ae_ae_of_complexTotal hP.isAngle.ae_not_isOfFinOrder,
    T.ae_ae_of_complexTotal (p := (· ∈ T.complexTotal.support)) Measure.support_mem_ae] with v real infinite support pos
  have real := real pos
  have graph (φ : T.complexGroup v) (u : 0 < φ.1.u) :=
    hP.exists_of_mem_support (real.mem_of_ae Measure.isClosed_support (support pos) φ.2 u)
  obtain ⟨g, infinite⟩ := real.exists_of_ae (infinite pos)
  obtain ⟨c, hc⟩ := real.exists_chart hP.isAngle ⟨real.injective_coord hP graph, real.surjective_coord _ (g := g) infinite⟩
  obtain ⟨τ, eq⟩ := exists_forall_eq (fun _ => hc.isCoefficient hP) (fun τ i => isCoefficient_parameterTrace (P τ i))
    fun z big => by simpa only [hc.complexCoord_eq] using graph ⟨_, hc.mem_complexGroup z⟩ (hc.u_pos_of_one_lt z big)
  exact ⟨c, τ, hc, eq⟩

end FontaineMazurTheory.Local.Tower.HasMoments
