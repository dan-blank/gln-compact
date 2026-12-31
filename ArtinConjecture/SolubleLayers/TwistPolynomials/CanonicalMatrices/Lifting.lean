import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.RigidityStep
import ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Specialisation
import ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.Valuations
import ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge

namespace ArtinSoluble.G.Can
open Matrix Charts Finset TwistRankBound

set_option linter.unusedSectionVars false
variable {K K' K'' Q H H' ι κ σ : Type} [Field K] [Field K'] [Field K''] [Fintype Q] [DecidableEq Q] [Fintype H]
  [DecidableEq H] [Group H] [Fintype H'] [DecidableEq H'] [Group H'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sp_comp (S : Sp K K') (T : Sp K' K'') : ∃ U : Sp K K'', ∀ {x y z}, S.R x y → T.R y z → U.R x z := by
  obtain ⟨U, h⟩ := Sp.of_spec <| (S.spec fun s : {s : K × K' × K'' // S.R s.1 s.2.1 ∧ T.R s.2.1 s.2.2} => s.2.1).trans
    (T.spec fun s => s.2.2)
  exact ⟨U, fun {x y z} a b => h ⟨(x, y, z), a, b⟩⟩

theorem minorSpecialisation_sum {S : Sp K K'} {x : ι → K} {x' : ι → K'} (h : ∀ s, S.R (x s) (x' s)) : S.R (∑ s, x s) (∑ s, x' s) := by
  obtain ⟨y, rfl, rfl⟩ := Sp.lift h
  exact ⟨∑ s, y s, map_sum .., map_sum ..⟩

theorem exists_valuationSubring_of_minorSpecialisation (S : Sp K K') : ∃ V : ValuationSubring K, ∀ {x x'}, S.R x x' → x ∈ V ∧ (V.valuation x < 1 ↔ x' = 0) := by
  obtain ⟨V, Ω, _, j, f, y, _, h1, h2⟩ := Gauge.exists_place (S.spec fun s : {s : K × K' // S.R s.1 s.2} => s.2)
  refine ⟨V, fun {x x'} h => ?_⟩
  obtain ⟨a, rfl, k⟩ : ∃ a : V, a = x ∧ f a = j x' := ⟨_, h1 ⟨(x, x'), h⟩, h2 _⟩
  refine ⟨a.2, ?_⟩
  rw [← V.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff f, k]; simp

theorem exists_specialisation_extension [IsAlgClosed K'] (S : Sp K K') (y : σ → K)
    (h : ∀ V : ValuationSubring K, (∀ {x x'}, S.R x x' → x ∈ V) → ∀ s, y s ∈ V) :
    ∃ (T : Sp K K') (y' : σ → K'), (∀ {x x'}, S.R x x' → T.R x x') ∧ ∀ s, T.R (y s) (y' s) := by
  obtain ⟨y', k⟩ := (S.spec fun s : {s : K × K' // S.R s.1 s.2} => s.2).extend y fun s =>
    iInf_valuationSubring_superset.le (Subring.mem_iInf.2 fun V => h V.1 (fun {x x'} r => V.2 ⟨⟨(x, x'), r⟩, rfl⟩) s)
  obtain ⟨T, k⟩ := Sp.of_spec k
  exact ⟨T, y', fun {x x'} r => k (.inl ⟨(x, x'), r⟩), fun s => k (.inr s)⟩

theorem bounded_of_mem [IsAlgClosed K] {V : ValuationSubring K} {M : Matrix ι ι K} (h : ∀ J, pminor M J ∈ V) :
    Bounded V.valuation M := by
  have := Gauge.infinite_residue V K
  obtain ⟨d, N, hd, e⟩ := exists_integral_gauge (R := V) (G := M) fun J => ⟨⟨_, h J⟩, rfl⟩
  refine ⟨fun i => V.valuation (d i), by simpa using hd, fun a b => ?_⟩
  rw [← div_le_one₀ (V.valuation.pos_iff.2 (hd b)), ← map_mul, ← map_div₀]
  exact (congrArg V.valuation (congrFun₂ e a b)).ge.trans (V.valuation_le_one _)

def act (b : Bool) (d : ι → K) (M : Matrix ι ι K) : Matrix ι ι K := gauge d (cond b Mᵀ M)

theorem exists_act {P P' : Pair ι K} (h : Equivalent P P') :
    ∃ (b : Bool) (d : ι → K), (∀ i, d i ≠ 0) ∧ P' = fun t => act b d (P t) := by
  obtain ⟨d, hd, h | h⟩ := h
  exacts [⟨false, d, hd, funext h⟩, ⟨true, d, hd, funext h⟩]

variable {d : ι → K}

theorem pminor_act (hd : ∀ i, d i ≠ 0) (b) (M : Matrix ι ι K) : pminor (act b d M) = pminor M := by
  rw [act, pminor_gauge hd]; cases b
  exacts [rfl, pminor_transpose M]

theorem gauge_submatrix (M : Matrix ι ι K) (a b : κ → ι) :
    (gauge d M).submatrix a b = diagonal (d ∘ a) * M.submatrix a b * diagonal (d ∘ b)⁻¹ := by
  ext i j; simp [gauge, div_eq_mul_inv]

theorem rank_act (b) (d : ι → K) (P : Pair ι K) : (diff fun t => act b d (P t)).rank ≤ (diff P).rank := by
  have : (diff fun t => act b d (P t)) = (act b d (diff P)).submatrix id id := by
    ext i j; cases b <;> simp [diff, act, gauge] <;> ring
  rw [this, act, gauge_submatrix]
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  cases b <;> simp

theorem det_act (hd : ∀ i, d i ≠ 0) {M : Matrix ι ι K} {a a' : κ → ι} (h : (M.submatrix a a').det ≠ 0)
    (h' : (M.submatrix a' a).det ≠ 0) (b) : ((act b d M).submatrix a a').det ≠ 0 := by
  rw [← det_transpose, transpose_submatrix] at h'
  cases b <;> simp [act, gauge_submatrix, prod_eq_zero_iff, hd, h, h']

variable {G : Matrix (Q × H) (Q × H) K} {G' : Matrix (Q × H') (Q × H') K} {φ : H' →* H}

theorem Cover.act (h : Cover G G' φ) (b) (d : Q × H → K) : Cover (act b d G) (act b (d ∘ Prod.map id φ) G') φ := by
  have h : Cover (cond b Gᵀ G) (cond b G'ᵀ G') φ := by cases b; exacts [h, h.transpose]
  have k (δ : φ.ker) : φ δ = 1 := δ.2
  unfold Can.act
  generalize cond b Gᵀ G = A at h ⊢
  generalize cond b G'ᵀ G' = A' at h ⊢
  exact ⟨h.surj, h.prime, fun δ q q' x y => by simp [gauge, k, h.inv],
    fun q q' x y => by simp [gauge, k, ← sum_div, ← Finset.mul_sum, h.push]⟩

theorem sum_fibre (φ : H' →* H) (F : Q × H' → K) (q y) :
    ∑ b with Prod.map id φ b = (q, φ y), F b = ∑ δ : φ.ker, F (q, δ * y) := by
  refine (sum_bij (fun (δ : φ.ker) _ => (q, δ * y)) (fun δ _ => by simp [φ.mem_ker.1 δ.2]) (by simp) ?_ (by simp)).symm
  rintro ⟨q', x⟩ h
  obtain ⟨rfl, k⟩ : q' = q ∧ φ x = φ y := by simpa using h
  obtain ⟨δ, rfl⟩ := exists_ker k.symm
  exact ⟨δ, mem_univ _, rfl⟩

theorem Cover.pushes (h : Cover G G' φ) : Pushes (Prod.map id φ) G' G := by
  rintro ⟨q, x⟩ ⟨q', y⟩
  obtain ⟨y, rfl⟩ := h.surj y
  rw [sum_fibre, h.push]; rfl

variable [IsAlgClosed K] {r : ℕ}

variable [CharZero K] [IsAlgClosed K'] {g : Matrix Q Q K} {U : Pair Q K'} {S : Sp K K'} {t : Bool}

theorem univ_det (hU : IsUniv id r U) (t) {e : κ ⊕ κ → Q} (he : Function.Injective e) :
    ((U t).submatrix (e ∘ .inr) (e ∘ .inl)).det ≠ 0 := by
  let E : Matrix Q Q K' := of fun a b => if ∃ i, e (.inr i) = a ∧ e (.inl i) = b then 1 else 0
  obtain ⟨S, h⟩ := Sp.of_spec (hU.spec (fun _ => E - Eᵀ) ⟨fun _ a b => by simp, by simp [diff]⟩)
  refine (Sp.M.det (S := S) (G' := 1) fun i j => ?_).ne_zero (by simp)
  simpa [ents, E, he.eq_iff, one_apply] using h (t, e (.inr i), e (.inl j))

end ArtinSoluble.G.Can
