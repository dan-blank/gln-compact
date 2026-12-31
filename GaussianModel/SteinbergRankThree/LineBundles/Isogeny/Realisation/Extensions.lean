import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Defs
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.CopiesAlongMaps
import GaussianModel.SteinbergRankThree.Labels.GroundFields
import GaussianModel.SteinbergRankThree.Adic.OperatorNorm
import GaussianModel.RankTwo.Foundations.ValuedLimits.Constants
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois GaussianFoundations.Integers Isogeny.World Filter
variable {L L' : Lin} {t : ℚ}

theorem World.mapHom_injective [Ranked L] [Ranked L'] (φ : Emb L L') : Function.Injective (Op.mapHom φ.toHom) :=
  fun _ _ h => Op.graph_inj.1 (φ.isometry.injective (by simpa only [Op.mapHom_apply, Op.graph_map] using congrArg Op.graph h))

theorem World.exists_op [Ranked L] [Ranked L'] (φ : Emb L L') {a : Op L'} : (∃ Z, φ Z = a.graph) → ∃ b, Op.mapHom φ.toHom b = a := fun ⟨Z, e⟩ =>
  ((Op.exists_graph (Γ := Z)).2 ⟨φ.isometry.injective (by simp [e]), φ.isometry.injective (by simp [e])⟩).imp fun b h => Op.graph_inj.1 (by simp [h, e])

section
variable [Sited L] [Sited L'] {F : Class L} {F' : Class L'} (σ : SitedFieldEmbedding L L')

theorem World.areCopies_smul {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → Equiv.Perm Site) (t i : Op L) (u : Coeffs (Op L)) :
    (AreCopies (Op.mapHom σ.toHom t) (Op.mapHom σ.toHom i) fun j => (u.map (Op.mapHom σ.toHom)).map (g j • ·)) ↔ AreCopies t i fun j => u.map (g j • ·) := by
  have (g : Equiv.Perm Site) a : g • Op.mapHom σ.toHom a = Op.mapHom σ.toHom (g • a) := Op.graph_inj.1 (by simp [σ.map_perm])
  simp only [← areCopies_map σ.toEmb (t := t), coeffs_map_map, this]

@[simps site param i u] def Over.map (W : Over F t) (h : ∀ X : L.Sub (Unit ⊕ Unit), F X → F' (σ X)) : Over F' t where
  site := W.site
  param := Op.mapHom σ.toHom W.param
  i := Op.mapHom σ.toHom W.i
  u := W.u.map (Op.mapHom σ.toHom)
  param_mul := by rw [← map_natCast (Op.mapHom σ.toHom), ← map_mul, W.param_mul, map_intCast]
  mem := by rw [entries_map, ← Set.image_pair, ← Set.image_union, Set.forall_mem_image]; exact fun a m => by simpa using h _ (W.mem a m)
  on_param := by simpa using W.on_param
  on_i := by simpa using W.on_i
  on_u := by simpa using W.on_u
  areCopies g h := (areCopies_smul σ ..).2 (W.areCopies g h)

end

theorem Over.nonempty_lin [Tensor L] {k : SubField L} (W : Over k.toClass t) : Nonempty (Over (⊤ : Class k.lin) t) := by
  obtain ⟨s, τ, i, u, e, m, oτ, oi, o, h⟩ := W
  obtain ⟨x, rfl⟩ := coeffs_surjective u
  replace m a h := exists_op k.incl.toEmb (k.exists_incl (m a h))
  obtain ⟨τ, rfl⟩ := m τ (by simp)
  obtain ⟨i, rfl⟩ := m i (by simp)
  choose y z using fun v => m (x v) (by simp)
  obtain rfl : _ = x := funext z
  exact ⟨s, τ, i, coeffs y, mapHom_injective k.incl.toEmb (by rwa [map_mul, map_natCast, map_intCast]), fun _ _ => trivial, by simpa using oτ,
    by simpa using oi, by rw [entries_coeffs, Set.forall_mem_range] at o ⊢; exact fun v => by simpa using o v,
    fun g j => (areCopies_smul k.incl ..).1 (h g j)⟩

theorem Over.nonempty_limit [World L] [World L'] {𝒰 e} (Λ : ModelUltralimit 𝒰 (fun _ => L) e L') (W : Over (Neutral : Class L) t) :
    Nonempty (Over (Neutral : Class L') t) := by
  have (ι : Type) (_ : Finite ι) (X : (constants L).lin.Sub ι) : ∃ Y, Λ.To (fun _ => (constants L).incl X) Y :=
    have x := (constants L).incl_mem X
    Λ.exists_lim (.of_ht_le (C := 0) (.of_forall fun _ => ⟨x.1, by simp [x.2]⟩))
  choose f h using this
  let σ : SitedFieldEmbedding (constants L).lin L' := ⟨⟨.mk' (f _ ‹_›) (fun X Y => (h ..).unique (by simpa using Λ.to_inf (h _ _ X) (h _ _ Y)))
    (fun g X => (h ..).unique (by simpa using Λ.to_map g (h _ _ X))) fun g X => (h ..).unique (by simpa using Λ.to_comap g (h _ _ X)),
    fun X => tendsto_nhds_unique (Λ.tendsto_rk (h _ _ X)) tendsto_const_nhds⟩, fun g X => (h ..).unique (Λ.to_perm g (h _ _ X))⟩
  exact ⟨(W.nonempty_lin (k := constants L)).some.map σ fun X _ => (h _ _ X).neutral fun _ => (constants L).incl_mem X⟩

open Maass RankTwoForms ValuedField
variable [Datum] {O : Origin} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} (𝔊 : Ground S 𝒱)

variable {𝔊}

end SteinbergRankThree.Isogeny
