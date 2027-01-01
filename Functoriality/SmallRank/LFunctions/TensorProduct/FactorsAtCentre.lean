import Functoriality.SmallRank.LFunctions.TensorProduct.PartialLFunctions
import Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
section
open NumberField Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.Sl
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction Ar
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {n m : ℕ} {v : Pl k}
theorem evq_ne_zero_of_cuspidal_of_rank_lt (I : In) {π : Cusp k (Fin n)} {τ : Cusp k (Fin m)} (hn : 0 < n) (lt : n < m) (c : Cu (localComponentClass τ v)) {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (τ.loc v) (ψv v) P Pd ε) (s : ℂ) : evq v P s ≠ 0 := fun z => by
  obtain ⟨g, gn, G, d, -⟩ := I.glob k n π v hn
  obtain ⟨g', gn', -, d', -⟩ := I.glob k m τ v (hn.trans lt)
  refine (BaseChangeAndInduction.lDiv (ptV k v) n m _ _ _ P Pd ε hn (hn.trans lt) G g g' gn gn' L s).1 z (scalarProduct_eq_zero_iff_disjoint.2 fun a ha hb => ?_)
  obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 ha
  rw [c.supp, Multiset.map_singleton, Multiset.mem_singleton] at hb
  have e := congrArg dm hb
  rw [rank_class_twist (nu_cont _), rank_classDual, d'] at e
  have : dm a ≤ rk (supp (localComponentClass π v)) := Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ ma)
  rw [rk_supp (hn.trans_eq d.symm), d] at this
  omega
theorem nz_sph (I : In) {π : Cusp k (Fin n)} {τ : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) (u : τ.Unitary) {χ : Hecke k}
    (hχ : UH χ) (sp : (π.loc v).Sph) (h1 : ∀ α ∈ sat (π.loc v), ‖α‖ = 1) {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ((π.tw χ).loc v) (τ.loc v) (ψv v) P Pd ε) {s : ℂ} (hs : 1 / 2 ≤ s.re) : evq v P s ≠ 0 := by
  obtain ⟨g0, gn0, -, d0, -⟩ := I.glob k n π v hn
  obtain ⟨g, gn, G, d, p, -⟩ := I.glob k n (π.tw χ) v hn
  obtain ⟨g', gn', -, d', p', -⟩ := I.glob k m τ v hm
  have c : Continuous (lch χ v) := χ.loc_cont v
  have pos := hn.trans_eq d0.symm
  have pos' := hm.trans_eq d'.symm
  have cu := allCuspidal_support pos
  have i1 := (segment_irreducible_product_holds _ _ _ G (gn_of_cus G cu)).2.2.2.2 n _ hn g0 gn0 sp
  have i2 := (segment_irreducible_product_holds _ _ _ G (gn_of_cus G cu)).2.2.1 i1 _ c
  have e := (segment_irreducible_product_holds _ _ _ G (gn_of_cus G (cu.tw c))).1 i2 (localComponentClass (π.tw χ) v) (localComponentClass τ v) (hn.trans_eq d.symm) p (by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twist, supp_tw c pos]
    exact ((Multiset.bind_congr fun a m => ((cu.tw c) a m).supp).trans (by
      rw [Multiset.bind_singleton, Multiset.map_id'])).symm) pos' p'
  rw [← (lp_le (x := ptV k v) G hn hm g g' gn gn' L).1]
  erw [e]
  simp only [LpM, Multiset.map_singleton, Multiset.prod_singleton, evq, Polynomial.eval_multiset_prod, Multiset.map_map]
  refine Multiset.prod_ne_zero fun z => ?_
  obtain ⟨a, ma, z⟩ := Multiset.mem_map.1 z
  obtain ⟨θ, t1, t2, rfl⟩ := unitarySupport_of_satake_norm_one I.glob hn sp h1 a ma
  have c' : Continuous (lch χ v * θ) := c.mul t1
  have k1 := cuspidal_charClass c'
  simp only [Function.comp, twist_charClass] at z
  rw [lp_comm G k1.pos pos' (k1.gp G) p'] at z
  obtain ⟨Qd, e', D⟩ := lp_spec G pos' k1.pos p' (k1.gp G)
  refine ((I.exp k m τ v hm u).2.2 _ _ Qd e' c' (fun a => ?_) (BaseChangeAndInduction.G.IsClassRankinSelbergData.any g' (good_chr c') D) s hs).1 z
  have : ‖(lch χ v a : ℂ)‖ = 1 := (congrArg (fun x : ℂˣ => ‖(x : ℂ)‖) (Hecke.loc_apply χ v a)).trans (hχ _)
  rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, this, t2, one_mul]
theorem fin0_one : Fin0 (Hecke.one k) := ⟨by
  have : (Hecke.one k).χ = 1 := MonoidHom.ext fun x => by simp [Hecke.one]
  rw [this]; exact IsOfFinOrder.one, fun x => by simp [Hecke.one]⟩
end AutomorphicTensorProduct.Sl
end
end
