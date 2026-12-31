import ArtinConjecture.AllFields.Assembly.GenericStalks
import ArtinConjecture.AllFields.EisensteinDivisor.Statement
import ArtinConjecture.AllFields.CharacterSpaces.Basic
import ArtinConjecture.AllFields.GaloisPoints.InitialPoints
import ArtinConjecture.AllFields.GaloisPoints.Special
import ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
noncomputable section
namespace ArtinAllFields.Top.Gen
open ArtinSoluble CA Gal IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R R' : Type} [CommRing O] [IsCoef p O] {n : ℕ}
  [CommRing A] [IsCNL A] [CommRing R] [CommRing R'] {b : Frame F} {S : F.Lev} {x : Pt O (S.Tor (n + 1)) R} {Th : Theory E O}

theorem exists_level (hF : F.IsBase (n + 1) b.A) (d : S.IsDeep) : ∃ T, S ≤ T ∧ Seeded n b T ∧ T.Large := by
  obtain ⟨T, l, -, h⟩ := backports_seeded_of_isDeep hF d _ Filter.univ_mem
  obtain ⟨𝒬, m, H⟩ := h.lasts
  obtain ⟨V, l', q, L⟩ := BaseChange₃.exists_level_large T h.full.witness h.full.witnessBar 𝒬 m
  exact ⟨V, l.trans l', (H V l' q).1, L⟩

theorem deep_of (h : S.IsDeep) {w} (m : w ∈ S.primes) (t : ¬ Wild w) : Deep w := (h _ (S.mem_primes.1 m)).resolve_left t

omit [IsCoef p O] in
theorem above_map {P : GPt F n R} (h : P.Above x) (g : R →+* R') [IsLocalHom g] (hg : Function.Surjective g) : (P.map g).Above (x.map g) where
  t_mem j u := h.t_mem j (.of_map g _ u)
  span := top_unique fun m _ => (map_span _ hg).2 ⟨m.map (Function.surjInv hg), h.span.ge trivial, by ext; exact Function.surjInv_eq hg _⟩
  wild v w a m i := by rw [GPt.δ_map, h.wild v w a m, Pt.coe_chr_map]
  diag a i u := h.diag a i (.of_map g _ (by rw [map_sub]; exact u))
  tame v m w := by
    obtain ⟨k, u, H⟩ := h.tame v m w
    refine ⟨k.map g, ⟨fun i l o => by simp [u.1 i l o], fun i => by simp [u.2]⟩, fun a m => ?_⟩
    rw [show unipotentConj (P.map g).t (k.map g) ((P.map g).x a) = _ from (map_uconj P.t g k (P.x a)).symm]
    exact ⟨fun i l o => (congrArg g ((H a m).1 i l o)).trans g.map_zero, fun i => congrArg g ((H a m).2 i)⟩

theorem on_of_fills (h1 : Th.ComplexesTheorems) (hS : S.Large) (h : Th.Fills S n) [IsCNL R] [Algebra A R] {P : GPt F n R} (s : S.IsSeedPt x.centre)
    (c : S.IsChain (S.ratios x.centre)) (ct : x.ContOver A) (fl : IsFlagged S A P) (ab : P.Above x) : Th.IsPointOfSheet x ∧ Th.Matches x P := by
  have key (a b : R) (H : ∀ {R' : Type} [CommRing R'] [IsLocalRing R'] (g : R →+* R'),
      Th.IsPointOfSheet (x.map g) ∧ Th.Matches (x.map g) (P.map g) → g a = g b) : a = b := by
    refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)).2 fun k => ?_
    rw [smul_eq_mul, Ideal.mul_top]
    rcases subsingleton_or_nontrivial (R ⧸ maximalIdeal R ^ k) with _ | _
    · exact Subsingleton.elim _ _
    have su := Ideal.Quotient.mk_surjective (I := maximalIdeal R ^ k)
    have := IsLocalRing.of_surjective' _ su
    have := IsLocalHom.of_surjective _ su
    have : IsArtinianRing (R ⧸ maximalIdeal R ^ k) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2
      ⟨k, by rw [← map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow]; exact Ideal.map_quotient_self _⟩
    exact H (Ideal.Quotient.mk (maximalIdeal R ^ k)) (h A _ _ (by rwa [Pt.centre_map]) (by rwa [Pt.centre_map])
      (ct.imp fun y e => ⟨e.1, fun μ u => e.2 μ (.of_map (Ideal.Quotient.mk (maximalIdeal R ^ k)) _ (by rw [map_sub]; exact u))⟩)
      (fl.map (.id A) le_rfl _ fun _ => rfl) (above_map ab _ su))
  have nr := Near.of_complete s
  refine ⟨⟨nr, bot_unique fun a m => key a 0 fun g o => ?_⟩, fun w hw φ hφ => Polynomial.ext fun i => key _ _ fun g o => ?_⟩
  · rw [map_zero]; exact (h1.on_map_iff hS nr o.1.near).1 o.1 m
  · rw [← Polynomial.coeff_map, ← (h1.atLevel hS n).hecke_map x g nr o.1 w hw, o.2 w hw φ hφ, GPt.mat_map]
    simp only [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim]
    rw [Matrix.charpoly_map, Polynomial.coeff_map]

variable [IsCNL R] {φ : Y n b S →+* A} {ι : O →+* A} {f : A →+* R} (hz : (Point.mk (((residue R).comp f).comp φ)).IsSeed)
include hz

variable (ok : Ok n b S)
include ok
variable [IsLocalHom φ] (hx : ((upt n b S).map φ).ToTorus b S ι f x) (ho : (((upt n b S).map φ).map f).InOrder S x.chr (maximalIdeal R))
include hx ho

theorem centre : S.IsSeedPt x.centre ∧ S.IsRegularPt x.centre ∧ S.ratios x.centre = (Point.mk (((residue R).comp f).comp φ)).characterRatioPrimes := by
  have k := torus_ker φ (hx.map (residue R))
    (fun w m d i => Ideal.mem_bot.2 ((map_sub (residue R) _ _).symm.trans ((residue_eq_zero_iff _).2 (ho w m d i)))) ok hz.le
  rw [show RingHom.ker (x.map (residue R)) = x.centre from Ideal.ext fun _ => residue_eq_zero_iff _] at k
  exact ⟨⟨inferInstance, k.1, by rw [k.2.1]; exact hz.seed⟩, fun I a c => hz.regular I ((k.2.2 I).1 ⟨a, c⟩), k.2.1⟩

end ArtinAllFields.Top.Gen
