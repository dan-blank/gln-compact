import GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Negligible
import GaussianModel.FormsAsCovers.FibrePowers.Comparison.Main

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent (Op OpHom Products)
open Grand.Variety (late)
open Grand.Volume (Exact ofMap)
open Grand.Toric (points)
open Grand.Chow (of)
open scoped Pointwise Grand.Volume

variable {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete F] [Complete Ω] [Products F] [Products Ω] {k₀ : SubField F} {k : SubField Ω} [Exact k₀] [Exact k]
  {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] {𝓕 : J → Factor} {φ₀ : Flow k₀} {φ : Flow k} {g : J' → J}
  {𝓑 : Compositum (fun b => 𝓕 (g b)) φ₀} {𝓚 : Compositum 𝓕 φ} {R₀ : ∀ b, (𝓕 (g b)).Ruler} {R : ∀ j, (𝓕 j).Ruler}

variable (𝓕 g) in
def expMap : (∀ b, (𝓕 (g b)).E) →+ ∀ j, (𝓕 j).E := .mk' (fun ψ => ∑ b, Pi.single (g b) (ψ b)) (by simp [Pi.single_add, Finset.sum_add_distrib])

theorem Compositum.flow_word (𝓚 : Compositum 𝓕 φ) {t : ℝ} (p : 0 < t) (a : ∀ j, ℕ → Op (𝓕 j).F) :
    OpHom.ofFEmb (φ.emb t) ∘ 𝓚.word a = 𝓚.word fun j => OpHom.ofFEmb ((𝓕 j).φ.emb t) ∘ a j := by
  refine (map_list_prod ((OpHom.ofFEmb (φ.emb t)).toRingHom.compLeft ℕ) _).trans (congrArg _ ?_)
  rw [List.map_map]
  exact List.map_congr_left fun j _ => funext fun n => Op.graph_inj.1 <| show (OpHom.ofFEmb _ _).graph = _ by simp only [Function.comp, Laurent.graph_ofFEmb, 𝓚.flow j p]

theorem Vol.Holds.systems {W X A} {𝓢 : 𝓚.smallness.Stable late W} : Vol.Holds (𝓚.monos 𝓢) X A → Systems k late X
  | ⟨_, r, o, _⟩ => .of_forall fun n => (r n).over (Finset.one_subset.1 (o n))

theorem Smallness.IsBase.hasFewFunctionsInMean_of_isBase {h P κ N v} (b : 𝓚.smallness.IsBase late h P κ N) (le : ∀ Λ, 0 < Λ → h N Λ ≤ v) : HasFewFunctionsInMean k late (P * N) κ v := fun Λ (z : 0 ≤ Λ) => by
  grw [hullIn_mono (b.negligible.systems.mul b.over) b.pos z (le_add_of_nonneg_right zero_le_one), b.eq (by positivity), le _ (by positivity)]

namespace Link
variable (L : Link g 𝓑 𝓚) (𝓢₀ : 𝓑.smallness.Stable late (𝓑.ruler R₀)) (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) {d₀ d : ℕ}

variable (𝓚 g) in
def restrict : Compositum (fun b => 𝓕 (g b)) φ := ⟨fun b => 𝓚.emb (g b), fun b => 𝓚.const (g b), fun b => 𝓚.flow (g b)⟩

theorem map_word (a) : OpHom.ofFEmb L.σ ∘ 𝓑.word a = (restrict g 𝓚).word a := by
  refine (map_list_prod ((OpHom.ofFEmb L.σ).toRingHom.compLeft ℕ) _).trans (congrArg _ ?_)
  rw [List.map_map]
  exact List.map_congr_left fun j _ => funext fun n => Op.graph_inj.1 <| show (OpHom.ofFEmb _ _).graph = _ by simp only [Function.comp, Laurent.graph_ofFEmb, L.same, restrict]

theorem mono_word {ψ : ∀ b, (𝓕 (g b)).E} {a} (h : ∀ b, (𝓕 (g b)).monos.Mono (ψ b) (a b)) : (𝓚.monos 𝓢).Mono (expMap 𝓕 g ψ) ((restrict g 𝓚).word a) := by
  rw [expMap, AddMonoidHom.mk'_apply, ← Finset.sum_map_toList, Compositum.word]
  induction (Finset.univ : Finset J').toList with
  | nil => exact (𝓚.monos 𝓢).one
  | cons b _ ih => exact (𝓚.monos 𝓢).mul (𝓚.mono_op 𝓢 (h b)) ih

theorem mono_unit (ψ) : (𝓚.monos 𝓢).Mono (expMap 𝓕 g ψ) (OpHom.ofFEmb L.σ ∘ 𝓑.unit ψ) :=
  (L.map_word _).symm ▸ mono_word 𝓢 fun b => ⟨_, (𝓕 (g b)).isUnits.agrees_rep _, rfl⟩

theorem negligible {P} (h : 𝓑.smallness.Negligible late P) : 𝓚.smallness.Negligible late (famMap L.σ P) := by
  have := Compositum.negligible_map (𝓚 := restrict g 𝓚) L.const (fun b => L.same b) h
  obtain ⟨X, x, under⟩ := (restrict g 𝓚).exists_under this
  rw [← Compositum.prod_image] at under
  exact (Smallness.Negligible.prod fun b _ δ d => 𝓚.small_emb (g b) (x b δ d)).under this.systems under

variable (flow : ∀ t > 0, ∀ A : F.Sub Unit, L.σ (φ₀.emb t A) = φ.emb t (L.σ A))
include flow

theorem exists_holds {P} (p : IsPolytope P) (z : 0 ≤ P) :
    ∃ X, Vol.Holds (𝓑.monos 𝓢₀) X (points P) ∧ Vol.Holds (𝓚.monos 𝓢) (famMap L.σ X) (points fun G => P (G.comp (expMap 𝓕 g))) := by
  obtain ⟨s, o, e⟩ := Volume.exists_digits p z
  have (ψ : s) j : ∃ a, (𝓕 (g j)).isUnits.Agrees (ψ.1 j) a ∧ (ψ.1 = 0 → a = 1) := by
    by_cases e : ψ.1 = 0; exacts [⟨1, e ▸ (𝓕 (g j)).isUnits.agrees_one, by simp⟩, ⟨_, (𝓕 (g j)).isUnits.agrees_rep _, by simp [e]⟩]
  choose a agree one using this
  let w b j n := ofMap (a b j n).1
  have mono {t : ℚ} (p : 0 < t) (b : s) j : (𝓕 (g j)).monos.Mono ((t • b.1) j) (OpHom.ofFEmb ((𝓕 (g j)).φ.emb t) ∘ w b j) :=
    ⟨_, (agree b j).flow (𝓕 (g j)).stable p, funext fun n => by simp only [Function.comp, Volume.ofMap_hom, w]⟩
  choose X r using fun n => Volume.exists_sys k₀ (.image (fun b => 𝓑.word (w b) n) .univ)
  have unit : 𝓑.word (w ⟨0, o⟩) = 1 := List.prod_eq_one (List.forall_mem_map.2 fun _ _ => by ext1; simp [w, one])
  have first := Vol.fills_row (𝓜 := 𝓑.monos 𝓢₀) (a := fun b => 𝓑.word (w b)) (ψ := fun b : s => b.1) (o := ⟨0, o⟩)
    (fun t p b => (𝓑.flow_word (Rat.cast_pos.2 p) _).symm ▸ 𝓑.mono_word 𝓢₀ (mono p b)) unit r
  have second := Vol.fills_row (𝓜 := 𝓚.monos 𝓢) (X := famMap L.σ X) (ψ := fun b : s => expMap 𝓕 g b.1) (a := fun b => (restrict g 𝓚).word (w b)) (o := ⟨0, o⟩)
    (fun t p b => by rw [Compositum.flow_word _ (Rat.cast_pos.2 p), ← map_rat_smul]; exact mono_word 𝓢 (mono p b))
    (by rw [← L.map_word, unit]; ext1; simp) fun n => by simpa only [Finset.image_image, ← L.map_word] using! rep_emb L.const (r n)
  obtain ⟨l, x, y⟩ := (((𝓑.sized 𝓢₀ (𝓑.isRow R₀)).fills_box first p z (by simpa using e)).and <| (𝓚.sized 𝓢 (𝓚.isRow R)).fills_box second (p.comp _) (fun _ => z _) <| by
    rw [Vol.points_comp p (expMap 𝓕 g), ← Set.image_smul_comm _ _ _ (map_rat_smul _ _), ← e, Set.image_add]; congr 1; ext; simp).exists
  refine ⟨Vol.box φ₀ X l, by simpa using x 1 one_pos, ?_⟩
  convert y 1 one_pos using 1
  · ext1 n
    rw [φ.along_one]
    simp only [famMap_apply, Vol.box, map_prod, Flow.along_apply]
    exact Finset.prod_congr rfl fun i _ => by rw [← (X n).sys_source]; simp (disch := positivity) only [sysMap_sys, Flow.flow_sys, flow]
  · simp

theorem isRuzsa (e₀ : 𝓢₀.D = d₀) (e : 𝓢.D = d) : IsRuzsa (𝓚.numbers 𝓢 e) (𝓑.numbers 𝓢₀ e₀) (expMap 𝓕 g) := fun P Q T p q t p0 q0 t0 big => by
  obtain ⟨X, x, x'⟩ := L.exists_holds 𝓢₀ 𝓢 flow p p0
  obtain ⟨V, y, y'⟩ := L.exists_holds 𝓢₀ 𝓢 flow q q0
  obtain ⟨M, f⟩ := (𝓚.sized 𝓢 (𝓚.isRow R)).exists_fills t t0
  replace f : Vol.Holds (𝓚.monos 𝓢) M (points T) := by simpa using f 1 one_pos
  replace big : 0 < Volume.vol (𝓑.numbers 𝓢₀ e₀) P := div_pos big (by positivity)
  have v0 := big.trans_le (Volume.vol_mono _ p (p.add q) (le_add_of_nonneg_right q0))
  have both := Toric.points_add p q ▸ x.mul y
  replace x' := Toric.points_add (p.comp _) t ▸ x'.mul f
  replace y' := Toric.points_add (q.comp _) t ▸ y'.mul f
  obtain ⟨Z, κ, first, second⟩ := 𝓢₀.exists_base₂ x.systems both.systems
  have neg := L.negligible first.negligible
  obtain ⟨S, μ, a, c⟩ := 𝓢.exists_base₂ (neg.systems.mul x'.systems) y'.systems
  obtain ⟨Λ, l, le⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (Volume.vol (𝓚.numbers 𝓢 e) ((fun G => Q (G.comp (expMap 𝓕 g))) + T)))).exists
  have := HasFewFunctionsInMean.foreign L.const 𝓢₀.rich 𝓢.rich (X := Z * X) (b := Volume.vol (𝓚.numbers 𝓢 e) ((fun G => P (G.comp (expMap 𝓕 g))) + T)) (μ := μ) (by
      change HasFewFunctionsInMean k late (famMap L.σ (Z * X) * (S * M)) _ _
      rw [mul_left_comm, map_mul, mul_assoc]
      exact a.hasFewFunctionsInMean_of_isBase fun Λ l => by grw [𝓢.negligible_mul_le neg x'.systems l.le, 𝓚.hull_holds 𝓢 e ((p.comp _).add t) l x', min_le_left])
    (a.negligible.systems.mul f.systems) (first.negligible.systems.mul x.systems) y.systems first.pos a.pos big v0.le
    (by simp [first.eq big.le, 𝓑.hull_holds 𝓢₀ e₀ p big x]) (by
      rw [mul_assoc]
      exact second.hasFewFunctionsInMean_of_isBase fun Λ l => by simp [second.eq v0.le, 𝓑.hull_holds 𝓢₀ e₀ (p.add q) l both, 𝓑.hull_holds 𝓢₀ e₀ (p.add q) v0 both]) Λ l.le
  change hullIn k late (famMap L.σ V * _) _ _ ≤ _ at this
  rw [mul_left_comm, c.eq l.le, 𝓚.hull_holds 𝓢 e ((q.comp _).add t) l y', min_eq_left le] at this
  simp only [Volume.vol, Chow.of_add (p.comp _).toric t.toric, Chow.of_add (q.comp _).toric t.toric, Chow.of_add p.toric q.toric] at this
  rw [Chow.map_of _ p.toric, Chow.map_of _ q.toric]
  exact ((div_le_iff₀ (by positivity)).1 this).trans_eq (by field_simp)

end Link
end FormsAsCovers.Powers
