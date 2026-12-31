import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Cochains
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardTypes
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FlipDefs
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
import ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.UniversalCover
namespace ArtinSoluble.C.Zeta.Flip.MixedPlaces
open Z NumberField
open Z.K (CMTypeData Induces FlipDat)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {k : IntermediateField ℚ Qb} [NumberField k] {g h : GQ}

theorem place_inducedPlace_eq_iff {v} : pl k (B.inducedPlace g) = pl k v ↔ ∃ h, Zeta.emb k g = Zeta.emb k h ∧ B.inducedPlace h = v := by
  simp only [place_eq_iff_exists_smul, emb_eq_iff]
  exact ⟨fun ⟨a, m, e⟩ => ⟨g * a⁻¹, by rwa [inv_mul_cancel_left, inv_mem_iff], by rwa [B.inducedPlace_mul, inv_inv]⟩,
    fun ⟨h, m, e⟩ => ⟨_, inv_mem m, by rwa [← B.inducedPlace_mul, mul_inv_cancel_left]⟩⟩

theorem conj_emb : ComplexEmbedding.conjugate (Zeta.emb k g) = Zeta.emb k (Qb.conj * g) := Std.conjugate_embOf

theorem induces {w} : Induces B.ι (Zeta.emb k g) w ↔ pl k (B.inducedPlace g) = w := by
  rw [eq_comm, IsDedekindDomain.HeightOneSpectrum.ext_iff, SetLike.ext_iff]
  exact forall_congr' fun x => iff_congr .rfl ((norm_emb_lt_one k g _).trans ((pl k _).valuation_lt_one_iff_mem x))

variable (B) in
structure Rep (X : CMTypeData k p) (Φ : Set GQ) : Prop where
  ι : X.ι = B.ι
  mem : ∀ g, Zeta.emb k g ∈ X.Φ ↔ g ∈ Φ

variable {X : CMTypeData k p} {Φ : Set GQ}

theorem Rep.ex (r : Rep B X Φ) (Q : Prop → Prop) (w) :
    (∃ σ, Q (σ ∈ X.Φ) ∧ Induces X.ι σ w) ↔ ∃ g, Q (g ∈ Φ) ∧ pl k (B.inducedPlace g) = w := by
  rw [(emb_onto k).exists]; simp only [r.ι, r.mem, induces]

theorem Rep.places (r : Rep B X Φ) (Q : Prop → Prop) (v) :
    (∃ σ, Q (σ ∈ X.Φ) ∧ Induces X.ι σ (pl k v)) ↔ v ∈ placesOf B.ι {g | Q (g ∈ Φ)} := by
  rw [r.ex, B.placesOf_eq]
  exact ⟨fun ⟨g, m, e⟩ => (place_inducedPlace_eq_iff.1 e).imp fun h => .imp_left fun e => by rwa [← r.mem, e, r.mem] at m, .imp fun g => .imp_right (congrArg _)⟩

theorem Rep.conn (r : Rep B X Φ) (v) : pl k v ∈ X.conn ↔ v ∈ placesOf B.ι Φ := r.places id v
theorem Rep.mixed (r : Rep B X t.Φ) (v) : pl k v ∈ X.mixed ↔ v ∈ t.mixed := (r.conn v).and (r.places Not v)

variable (t star) in
structure Dat {D : P.Boundary p ℂ_[p]} {f : ℕ} (T : FlipDat X D f) : Prop where
  two : 2 ≤ f
  c : T.c = .id _
  rep : Rep B X (B.type star)
  rep' : ∀ cs, Rep B (T.cm cs 0) t.Φ
  Ω : ∀ cs g m, (T.cm cs 0).Ω ⟨Zeta.emb k g, m⟩ = t.Ω g
  mixed : ∀ g, B.inducedPlace g ∈ t.mixed ↔ ∃ u r, Zeta.emb k g = T.τ u r
  ord : ∀ g, B.inducedPlace g ∉ t.mixed → (g ∈ t.Φ ↔ g ∈ B.type star)
  po : ∃ g ∈ B.type star, B.inducedPlace g ∉ t.mixed
  et : ∃ g ∉ B.type star, B.inducedPlace g ∉ t.mixed

end ArtinSoluble.C.Zeta.Flip.MixedPlaces
