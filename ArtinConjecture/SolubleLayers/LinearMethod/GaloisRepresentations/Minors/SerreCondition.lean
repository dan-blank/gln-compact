import ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Minors.GradeTwo
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Normality
namespace ArtinSoluble.L.Rep.Minors
open IsLocalRing Iwasawa Iwasawa.Kernel
variable {p : ℕ} [Fact p.Prime] {A B G ι : Type} [CommRing A] [CommRing B] [Fintype ι] [CommGroup G] [TopologicalSpace G]
  [IsFiniteZpModule p G] {f : A →+* B} {c : B} {e : ι → B}

theorem piEquiv_sum (r : ι → Iwasawa A G) (k) :
    piEquiv B G (∑ i, algebraMap B _ (e i) * mapCoeff G f (r i)) k = ∑ i, e i * f (piEquiv A G (r i) k) := by
  simp [← Algebra.smul_def, piEquiv_mapCoeff]

theorem coeff_mul [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] {I : Ideal B} {T : B}
    (K : Bdry.Coord I T f) (n a x) : K.coeff n (algebraMap B _ (f a) * x) = a * K.coeff n x :=
  Bdry.eq_of_terms (maximalIdeal A) (fun x => K.coeff n (algebraMap B _ (f a) * x)) (a * K.coeff n ·)
    (fun k x y h => by simpa [mul_sub] using K.coeff_mem (Ideal.mul_mem_left _ (algebraMap B _ (f a)) h) n)
    (fun k x y h => by simpa [mul_sub] using Ideal.mul_mem_left _ a (K.coeff_mem h n))
    (fun b l => by rw [← mul_assoc, ← map_mul, K.coeff_term, K.coeff_term]; simp [Bdry.Coord.co, K.Φ_j]) x

section
variable [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [IsLocalRing B] [IsNoetherianRing B] [PComplete p B] [IsAdicComplete (maximalIdeal B) B] (E : Edge p G)

theorem Frames.indep_edge [IsLocalHom f] (F : Frames f c e) (r : ι → E.𝔸 A) (h : ∑ i, algebraMap B _ (e i) * E.spec f (r i) = 0) (i) :
    r i = 0 := by
  obtain ⟨E', hD, k⟩ := E.exists_top
  refine (map_eq_zero_iff _ (Edge.map_id_injective A k)).1 ((E'.coord A hD).eq_zero fun n =>
    (piEquiv A E'.D₀).map_eq_zero_iff.1 (funext fun l => ?_))
  refine F.indep (fun i => piEquiv A E'.D₀ ((E'.coord A hD).coeff n (Edge.map k (.id A) (r i))) l) ?_ i
  have h1 (b : B) : Edge.map k (.id B) (algebraMap B _ b) = algebraMap _ _ ((push B E'.incl₀).toRingHom (algebraMap B _ b)) := by
    rw [IsScalarTower.algebraMap_apply B (Iwasawa B G), Edge.map_algebraMap]; simp
  have h2 := congrArg (fun x => (E'.coord B hD).coeff n (Edge.map k (.id B) x)) h
  simp only [map_sum, map_mul, map_zero, h1, coeff_mul, ← Edge.spec_map, (E'.coord A hD).coeff_map (E'.coord B hD) (E'.extends_spec f)
    (mapCoeff _ f) (E'.mapCoeff_T f) fun s => by simp [push_mapCoeff]] at h2
  rw [← piEquiv_sum, h2, map_zero]
  rfl

end

noncomputable def small (a : A) (U : OpenSubgroup G) : Ideal (Iwasawa A G) := (Ideal.span {algebraMap A _ a}).comap (proj U)

variable [PComplete p A] {u : A} (hp : u ∣ p) (m : ℕ) (U : OpenSubgroup G)

include hp in
theorem mem_radical_small : algebraMap A _ u ∈ (small (u ^ m) U).radical ∧ ↑p ∈ (small (u ^ m) U).radical ∧
    ∀ g, of A g - 1 ∈ (small (u ^ m) U).radical := by
  have h1 : algebraMap A _ u ∈ (small (u ^ m) U).radical := ⟨m, Ideal.subset_span (by rw [← map_pow, AlgHom.commutes]; rfl)⟩
  have h2 := Ideal.mem_of_dvd _ (map_dvd _ hp) h1
  rw [map_natCast] at h2
  refine ⟨h1, h2, fun g => ?_⟩
  obtain ⟨n, hn⟩ := IsFiniteZpModule.pow_mem U g
  refine Ideal.radical_isRadical _ (sub_one_mem_radical_of_pow (n := n) Fact.out h2 (Ideal.le_radical (Ideal.ker_le_comap _ ?_)))
  rw [ker_proj (p := p), ← map_pow]
  exact of_sub_one_mem_augIdeal hn

include hp in
theorem exists_aug_pow {I : Ideal (Iwasawa A G)} (hI : small (u ^ m) U ≤ I) {s z} (h : s * z ∈ I) : ∃ n : ℕ, aug A G s ^ n • z ∈ I := by
  obtain ⟨n, hn⟩ := ((ker_aug (p := p)).trans_le (augIdeal_le.2 fun g _ => (mem_radical_small hp m U).2.2 g))
    (x := algebraMap A _ (aug A G s) - s) (by simp)
  have := sub_dvd_pow_sub_pow (algebraMap A _ (aug A G s)) (algebraMap A _ (aug A G s) - s) n
  rw [sub_sub_cancel] at this
  refine ⟨n, (I.sub_mem_iff_left (I.mul_mem_right z (hI hn))).1 ?_⟩
  rw [Algebra.smul_def, map_pow, ← sub_mul]
  exact I.mem_of_dvd (mul_dvd_mul_right this z) h

theorem Grade.level [IsNoetherianRing A] [IsNoetherianRing B] [PComplete p B] (r : Reduction A B) (hp : r.u ∣ p) {x : Ideal B}
    [hx : x.IsPrime] {d : ι → Iwasawa A G} (H : Grade (x.comap (aug B G)) fun i => mapCoeff G r.π (d i)) :
    ∃ m' > m, ∃ U' ≤ U, ∀ v : ι → Iwasawa A G, (∀ i j, d i * v j - d j * v i ∈ small (r.u ^ m') U') →
      ∀ i a s, r.π (aug A G s) ∉ x → proj U (s * d i) ∈ Ideal.span {a, algebraMap A _ (r.u ^ m)} →
        ∃ t, r.π t ∉ x ∧ t • proj U (v i) ∈ Ideal.span {a, algebraMap A _ (r.u ^ m)} := by
  have hk : RingHom.ker r.π = .span {r.u} := Ideal.ext fun a => (r.ker a).trans Ideal.mem_span_singleton.symm
  let r' : Reduction (Iwasawa A G) (Iwasawa B G) := ⟨algebraMap A _ r.u, mapCoeff G r.π, mapCoeff_surjective (p := p) r.surj,
    fun a => by
      rw [← RingHom.mem_ker, ker_mapCoeff (p := p) _ (IsNoetherian.noetherian _), hk, Ideal.map_span, Set.image_singleton,
        Ideal.mem_span_singleton],
    fun a h => (piEquiv A G).map_eq_zero_iff.1 (funext fun k => r.reg _ (by simpa [← Algebra.smul_def] using congr(piEquiv A G $h k)))⟩
  obtain ⟨h1, h2, h3⟩ := mem_radical_small hp m U
  obtain ⟨k, K⟩ := Grade.near r' H h1
  obtain ⟨n, hn⟩ := (small (r.u ^ m) U).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  obtain ⟨V, hV⟩ := AdicCont.of_sub_one_mem (p := p) (χ := univChar A G) h2 h3 (n * k)
  have le : small (r.u ^ (n * k + m + 1)) (U ⊓ V) ≤ small (r.u ^ m) U ^ k := by
    refine le_trans (fun z hz => ?_) (Ideal.pow_right_mono hn k)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hz
    obtain ⟨y, rfl⟩ := proj_surjective _ y
    rw [← pow_mul]
    refine (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ y (Ideal.pow_le_pow_right (by omega)
      (Ideal.pow_mem_pow h1 (n * k + m + 1))))).1 ((ker_proj (p := p) (U ⊓ V)).trans_le (augIdeal_le.2 fun g h => hV g h.2) ?_)
    rw [RingHom.sub_mem_ker_iff, ← hy, ← map_pow, map_mul, AlgHom.commutes]
  refine ⟨n * k + m + 1, by omega, U ⊓ V, inf_le_left, fun v hv i a s hs ha => ?_⟩
  obtain ⟨t, c, ht, e⟩ := K v fun i j => le (hv i j)
  have hI : small (r.u ^ m) U ≤ (Ideal.span {a, algebraMap A _ (r.u ^ m)}).comap (proj U) :=
    Ideal.comap_mono (Ideal.span_mono (Set.subset_insert _ _))
  obtain ⟨l, hl⟩ := exists_aug_pow hp m U hI (s := s * t) (z := v i) (by
    rw [show s * t * v i = s * (t * v i - c * d i) + c * (s * d i) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ (hI (e i))) (Ideal.mul_mem_left _ _ ha))
  refine ⟨aug A G (s * t) ^ l, ?_, by rwa [← map_smul]⟩
  rw [map_pow, map_mul, map_mul]
  exact mt (hx.mem_of_pow_mem l) (hx.mul_notMem hs (by simpa [r', aug_mapCoeff] using ht))

end ArtinSoluble.L.Rep.Minors
