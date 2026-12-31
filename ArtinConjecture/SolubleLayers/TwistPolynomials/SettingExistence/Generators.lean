import ArtinConjecture.SolubleLayers.TwistPolynomials.Setting
import ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.Lines
noncomputable section
namespace ArtinSoluble.G.MkFrame
open R
variable {p : ℕ}

theorem equivariant {β : Type} [Nonempty β] (H : Subgroup (𝔾 p)) (act : 𝔾 p → β → β) (hm : ∀ g h b, act (g * h) b = act g (act h b))
    (P : Place p → β → Prop) (hP : ∀ g ∈ H, ∀ w b, P w b → P (g • w) (act g b)) : ∃ F : Place p → β, ∀ v b, P v b →
      (∀ g ∈ H, g ∈ v.D → act g b = b) → ∀ w ∈ v.prime H, P w (F w) ∧ ∀ g ∈ H, F (g • w) = act g (F w) := by
  have one : ∀ s : Set (Place p), (∃ v b, P v b ∧ (∀ g ∈ H, g ∈ v.D → act g b = b) ∧ v.prime H = s) →
      ∃ F : Place p → β, ∀ w ∈ s, P w (F w) ∧ ∀ g ∈ H, F (g • w) = act g (F w) := by
    rintro _ ⟨v, b, h1, h2, rfl⟩
    choose! k k1 k2 using fun w (h : w ∈ v.prime H) => show ∃ g ∈ H, g • v = w from h
    have key : ∀ g ∈ H, act (k (g • v)) b = act g b := fun g hg => by
      have m : g • v ∈ v.prime H := ⟨g, hg, rfl⟩
      rw [← mul_inv_cancel_left g (k _), hm, h2 _ (mul_mem (inv_mem hg) (k1 _ m)) (Place.mem_D.2 (by rw [mul_smul, k2 _ m, inv_smul_smul]))]
    refine ⟨fun w => act (k w) b, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    simp only [key a ha]
    exact ⟨hP a ha _ _ h1, fun g hg => by rw [← mul_smul, key _ (mul_mem hg ha), hm]⟩
  choose! F hF using one
  refine ⟨fun w => F (w.prime H) w, fun v b h1 h2 w hw => ?_⟩
  obtain ⟨a, e⟩ := hF _ ⟨v, b, h1, h2, (Place.prime_eq_of_mem hw).symm⟩ w (w.mem_prime_self H)
  exact ⟨a, fun g hg => by dsimp only; rw [Place.prime_eq_of_mem (v := g • w) ⟨g, hg, rfl⟩, e g hg]⟩

variable [hp : Fact p.Prime] (D : Setting p)

open Classical in
def actτ (g t : 𝔾 p) : 𝔾 p := g * (if g ∈ D.E.E then t else t⁻¹) * g⁻¹

theorem actτ_mul (g h t) : actτ D (g * h) t = actτ D g (actτ D h t) := by
  have e : g * h ∈ D.E.E ↔ (g ∈ D.E.E ↔ h ∈ D.E.E) := Subgroup.mul_mem_iff_of_index_two D.E.index_eq
  by_cases a : g ∈ D.E.E <;> by_cases b : h ∈ D.E.E <;> simp [actτ, e, a, b, mul_assoc]

theorem actτ_K {g} (hg : g ∈ D.K) (t) : actτ D g t = g * t * g⁻¹ := by rw [actτ, if_pos (D.K_le_E hg)]

theorem exists_fixed {w : Place p} (h : Line D w) : ∃ (v : Place p) (τ φ : 𝔾 p), w ∈ v.prime D.Kc ∧ v.IsMoving ∧ τ ∈ v.I ∧ v.tame τ = 1 ∧
    v.IsFrob D.K φ ∧ ∀ g ∈ D.Kc, g ∈ v.D → actτ D g τ = τ ∧ g * φ * g⁻¹ = φ := by
  have key : ∀ {v : Place p} {τ φ g}, v.IsDeep D.K → τ ∈ v.I → v.IsFrob D.K φ → g ∈ D.K → g ∈ v.D → actτ D g τ = τ ∧ g * φ * g⁻¹ = φ :=
    fun {v _ _ _} d t f a b => ⟨(actτ_K D a _).trans (d.commute ⟨b, a⟩ ⟨v.I_le_D t, D.K_fixed _ (d.1.toAbsoluteGalois_eq_one_of_mem_inertia t)⟩).mul_inv_cancel,
      (d.commute ⟨b, a⟩ ⟨f.mem_D, f.mem⟩).mul_inv_cancel⟩
  rcases h.kind with ⟨q, k, hk, e⟩ | ⟨hg, φ, hφ, -⟩
  · have key := fun g => key (g := g) q.isDeep.deep q.isDeep.isTau.1.1 q.isDeep.isFrob
    refine ⟨q.w, q.τ, q.φ, ⟨k, D.setting_le_conjugationFixedField hk, e⟩, q.isDeep.moving, q.isDeep.isTau.1.1, q.tame_τ, q.isDeep.isFrob, fun g hg hD => ?_⟩
    refine (D.mem_Kc.1 hg).elim (key g · hD) fun hK => ?_
    obtain ⟨n, hn, e⟩ := Red.exists_c_smul q
    obtain ⟨g, rfl⟩ := mul_left_surjective (n * D.c) g
    obtain ⟨e1, e2, e3⟩ := Marked.ext_iff.1 e
    obtain ⟨a, b⟩ := key g (by simpa [mul_assoc] using mul_mem (D.conj_mem_K (inv_mem D.c_mem_F) (D.N_le_K (inv_mem hn))) hK)
      ((q.w.D.mul_mem_cancel_left (Place.mem_D.2 e1)).1 hD)
    constructor
    · rw [actτ_mul, a, actτ, if_neg fun h : n * D.c ∈ D.E.E =>
        D.c_notMem_E ((D.E.E.toSubgroup.mul_mem_cancel_left (D.K_le_E (D.N_le_K hn))).1 h), ← conj_inv, inv_eq_iff_eq_inv]
      exact e2
    · calc _ = n * D.c * (g * q.φ * g⁻¹) * (n * D.c)⁻¹ := by group
        _ = _ := by rw [b]; exact e3
  · obtain ⟨τ, t1, t2⟩ := Place.tame_surjOn hg.1 1
    exact ⟨w, τ, φ, w.mem_prime_self _, h.deep.1, t1, t2, hφ, fun g a b => key h.deep t1 hφ (hg.split ⟨b, a⟩) b⟩

theorem line_of_probe (q : D.Probe) : Line D q.w := ⟨q.isDeep.deep, fun h => q.not_good (D.R_good h), .inl ⟨q, q.w.mem_prime_self _⟩⟩

theorem frob_conj {w : Place p} {g φ} (hg : g ∈ D.F) (h : w.IsFrob D.K φ) : (g • w).IsFrob D.K (g * φ * g⁻¹) :=
  h.conj fun x => ⟨fun k => by simpa [mul_assoc] using D.conj_mem_K (inv_mem hg) k, D.conj_mem_K hg⟩

theorem exists_φ : ∃ φ : Place p → 𝔾 p, (∀ w, Line D w → w.IsFrob D.K (φ w) ∧ ∀ g ∈ D.Kc, φ (g • w) = g * φ w * g⁻¹) ∧
    ∀ q : D.Probe, φ q.w = q.φ := by
  obtain ⟨F, hF⟩ := equivariant D.Kc (fun g t : 𝔾 p => g * t * g⁻¹) (fun _ _ _ => by group) (fun w t => w.IsFrob D.K t)
    fun g hg w t => frob_conj D (D.basicData_Kc_le_F hg)
  have H : ∀ w, Line D w → w.IsFrob D.K (F w) ∧ ∀ g ∈ D.Kc, F (g • w) = g * F w * g⁻¹ := fun w h => by
    obtain ⟨v, τ, φ, h1, -, -, -, h4, h5⟩ := exists_fixed D h
    exact hF v φ h4 (fun g a b => (h5 g a b).2) w h1
  refine ⟨F, H, fun q => inv_mul_eq_one.1 ?_⟩
  obtain ⟨a, b⟩ := H _ (line_of_probe D q)
  obtain ⟨n, hn, e⟩ := Red.exists_c_smul q
  obtain ⟨e1, -, e3⟩ := Marked.ext_iff.1 e
  simp only [Marked.smul_w, Marked.smul_φ] at e1 e3
  have hI : (F q.w)⁻¹ * q.φ ∈ q.w.I := (a.isFrob_iff.1 q.isDeep.isFrob).1
  have := q.w.tame_conj (n * D.c) (Place.eps_eq_one_of_mem_I q.notMem_pPlaces hI)
  rw [← conj_mul, ← conj_inv, ← b _ (mul_mem (D.setting_le_conjugationFixedField (D.N_le_K hn)) D.conjugation_mem_conjugationFixedField), e1, e3, map_mul, D.eps_N hn, D.eps_c] at this
  have h0 : q.w.tame 1 = 0 := by simpa using q.w.tame_mul 1 1
  exact q.isDeep.moving.tame_injOn hI (one_mem _) ((self_eq_neg.1 (this.trans (by simp))).trans h0.symm)

end ArtinSoluble.G.MkFrame
