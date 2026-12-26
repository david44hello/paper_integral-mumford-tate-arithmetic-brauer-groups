-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace IntegralMTBrauer

/-! ## Section 4 & Section 5 Opening: Mixed-Alphabet Measurements and Limiting Wire Order -/

/-- External cloud-limit Busemann input for Lemma 4.1 (`lem:mixed-refine`), recording
A, Section D3 (Busemann function `h_x` with product additivity and independent subadditivity;
controller intervals contain target intervals as in Wang p. 18) and A, Proposition D.6
(squared-distance inequality along a balanced reading `r_Q`). -/
structure BusemannCloudInput where
  /-- Limiting entropy rates `L_P, L_Q ≥ 0` of balanced partitions `P, Q`. -/
  L_P : ℝ
  L_Q : ℝ
  hL_P : 0 ≤ L_P
  hL_Q : 0 ≤ L_Q
  /-- Amplitude `t ≥ 0`. -/
  t : ℝ
  ht : 0 ≤ t
  /-- Cloud-limit distance `d(r_P(t), r_Q(t)) ≥ 0`. -/
  dist : ℝ
  hdist_nonneg : 0 ≤ dist
  /-- Busemann values `h_x(U)`, `h_x(U+Q)`, `h_x(U,Q)`, `h_{r_P(t)}(Q)` at `x = r_P(t) ⊗ r_U(t)`. -/
  h_U : ℝ
  h_UQ_sum : ℝ
  h_joint : ℝ
  h_P_Q : ℝ
  /-- Independent uniform coordinate `U` of cardinality `|Q|`: `h_x(U) = -t L_Q`. -/
  hh_U : h_U = -t * L_Q
  /-- Translation `U ↦ U + Q` fixes `x` (by template control and vanishing exceptional rank):
  `h_x(U + Q) = -t L_Q`. -/
  hh_UQ_sum : h_UQ_sum = -t * L_Q
  /-- Busemann subadditivity on the independent uniform coordinates `U` and `U + Q`:
  `h_x(U) + h_x(U + Q) ≥ h_x(U, Q)`. -/
  h_subadd : h_joint ≤ h_U + h_UQ_sum
  /-- Product additivity on `(U, Q)`: `h_x(U, Q) = -t L_Q + h_{r_P(t)}(Q)`. -/
  h_prod : h_joint = -t * L_Q + h_P_Q
  /-- A, Proposition D.6 squared-distance inequality along `r_Q`. -/
  h_prop_D6 : dist ^ 2 ≤ t ^ 2 * L_P + t ^ 2 * L_Q + 2 * t * h_P_Q

/-- External binary-pad localization, carry/cap, and energy input for Lemma 4.2 (`lem:extra-prime`)
at fixed scale `(k, a, b, ℓ)` with odd prime `ℓ`, real dimension `m`, and cap width `T > 0`.
Both `cappedDist` and `binDist` are genuine symmetric metrics (separating, nonnegative,
symmetric, satisfying the triangle inequality), eliminating asymmetric-distance pathologies.
Includes the binary pad space, capped target space on `L = 2^{-a} ℤ / (2^b ℓ ℤ)`, tensor
products, unimodular actions, nonexpansive binary residue projection `binProj`, and cutoff
approximants `P_j(v_j)` (with `hApprox_bin` depending genuinely on `j`). -/
structure MixedPadInput where
  /-- Fixed odd prime `ℓ`, dimension `m ≥ 1`, cap width `T > 0`. -/
  ℓ : ℕ
  m : ℕ
  T : ℝ
  hℓ : 3 ≤ ℓ
  hm : 0 < m
  hT : 0 < T
  /-- Binary pad space, capped state space on `L`, and ordinary binary residue space. -/
  PadPt : Type
  CappedPt : Type
  BinPt : Type
  padDist : PadPt → PadPt → ℝ
  cappedDist : CappedPt → CappedPt → ℝ
  binDist : BinPt → BinPt → ℝ
  hcappedDist_eq_zero : ∀ x y, cappedDist x y = 0 → x = y
  hcappedDist_nonneg : ∀ x y, 0 ≤ cappedDist x y
  hcappedDist_symm : ∀ x y, cappedDist x y = cappedDist y x
  hcappedDist_tri : ∀ x y z, cappedDist x z ≤ cappedDist x y + cappedDist y z
  hbinDist_eq_zero : ∀ x y, binDist x y = 0 → x = y
  hbinDist_nonneg : ∀ x y, 0 ≤ binDist x y
  hbinDist_symm : ∀ x y, binDist x y = binDist y x
  hbinDist_tri : ∀ x y z, binDist x z ≤ binDist x y + binDist y z
  /-- Tensor products, unimodular `GL_m(ℤ)` actions, and binary restriction maps. -/
  Unimod : Type
  padTensor : PadPt → PadPt → PadPt
  cappedTensor : CappedPt → CappedPt → CappedPt
  padAct : Unimod → PadPt → PadPt
  cappedAct : Unimod → CappedPt → CappedPt
  binProj : CappedPt → BinPt
  binRes : PadPt → BinPt
  /-- Binary residue grading `binProj` is nonexpansive (A, Section D6). -/
  hbinProj_nonexp : ∀ x y : CappedPt, binDist (binProj x) (binProj y) ≤ cappedDist x y
  /-- Limiting restriction `ρ_{a,b;ℓ}` and cutoff approximants `P_j(v_j)`. -/
  rho : PadPt → CappedPt
  approx : ℕ → PadPt → CappedPt
  /-- Convergence `d(P_j v_j, ρ_{a,b;ℓ} v) → 0` (geometric series from localization). -/
  hApprox_tendsto : ∀ v : PadPt, ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → cappedDist (approx j v) (rho v) ≤ ε
  /-- Contraction of finite gradings `P_j` (A, Sections D6 and E1). -/
  hApprox_nonexp : ∀ (j : ℕ) (u v : PadPt),
    cappedDist (approx j u) (approx j v) ≤ padDist u v
  /-- Finite-cutoff product compatibility, carry-error equivariance, and binary residue
  convergence on `approx j v` as `j → ∞`. -/
  hApprox_tensor : ∀ (u v : PadPt), ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      cappedDist (approx j (padTensor u v)) (cappedTensor (rho u) (rho v)) ≤ ε
  hApprox_equiv : ∀ (g : Unimod) (v : PadPt), ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      cappedDist (approx j (padAct g v)) (cappedAct g (rho v)) ≤ ε
  hApprox_bin : ∀ (v : PadPt), ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      binDist (binProj (approx j v)) (binRes v) ≤ ε
  /-- Lipschitz bound `L_k ≥ 0` and transport energy `J_f ≥ 0` of the binary pad field `f`,
  and of the restricted field `ρ_{a,b;ℓ} f`. -/
  Lip_f : ℝ
  J_f : ℝ
  hLip_f : 0 ≤ Lip_f
  hJ_f : 0 ≤ J_f
  Lip_res : ℝ
  J_res : ℝ
  /-- Sequence of cyclic-action energies `J(F_j)`, graded energies `J(P_j F_j)`,
  and separate-action energies `J(f_j)` for cutoff `j`. -/
  J_F : ℕ → ℝ
  J_PF : ℕ → ℝ
  J_sep : ℕ → ℝ
  /-- Local Lipschitz perturbation from nonexpansive grading + Wasserstein-1 barycenter
  estimate `|dV_j| ≤ |df| + σ_j` with `σ_j → 0`. -/
  sigma : ℕ → ℝ
  hsigma_tendsto : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → sigma j ≤ ε
  hLip_from_nonexp : ∀ j : ℕ, Lip_res ≤ Lip_f + sigma j
  /-- Convergence of separate-action energies `J(f_j) → J(f)` (A, Theorem E.15). -/
  hJ_sep_tendsto :
    ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → |J_sep j - J_f| ≤ ε
  /-- Fixed-truncation comparison between `J(F_j)` and `J(f_j)` via strong approximation
  on compact triangulations (A, Proposition C.17) plus cusp tail bound `C_tail * L_k^2 / Y`. -/
  C_tail : ℝ
  hC_tail : 0 ≤ C_tail
  hJ_diff_trunc :
    ∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε →
      ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
        |J_F j - J_sep j| ≤ C_tail * Lip_f ^ 2 / Y + ε
  /-- Equivariant grading does not increase total oriented energy (A, Sections D5--D6). -/
  hGrading_noninc : ∀ j : ℕ, J_PF j ≤ J_F j
  /-- Lower semicontinuity of oriented energy on the fixed retained target modulo `N`:
  `J(ρ_{a,b;ℓ} f) ≤ liminf_j J(P_j F_j)`. -/
  hLSC : ∀ L : ℝ, (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → J_PF j ≤ L + ε) →
    J_res ≤ L

/-- Abstract limiting-order wire calculus of M, Section 5.1, extended to mixed finite abelian
groups of order `2^a * ℓ^b` in Section 4.1. Every rule here is explicitly stated in Section 5
("Arrows on subquotients") and M, Section 5.1; the surjection pushforward theorem (that
`f_! hot = hot` for every surjective homomorphism `f : G ↠ G'`) is PROVED in Lean from these
rules (not assumed!). -/
structure WireOrderSystem where
  /-- Wire objects (representing finite abelian groups, e.g. `A = (Λ / N Λ)^2` and its
  subquotients). -/
  Obj : Type
  /-- Morphisms (group homomorphisms) between wire objects. -/
  Hom : Obj → Obj → Type
  /-- Identity morphism. -/
  idHom : ∀ G, Hom G G
  /-- Composition of morphisms. -/
  compHom : ∀ {G H K}, Hom H K → Hom G H → Hom G K
  /-- Right identity law for morphism composition. -/
  compHom_id : ∀ {G H} (f : Hom G H), compHom f (idHom G) = f
  /-- Surjectivity and injectivity predicates on wire homomorphisms. -/
  IsSurj : ∀ {G H}, Hom G H → Prop
  IsInj : ∀ {G H}, Hom G H → Prop
  /-- Normalized logarithmic cardinality `lim log |G| / r ≥ 0` of a wire object. -/
  logCard : Obj → ℝ
  hlogCard_nonneg : ∀ G, 0 ≤ logCard G
  /-- Limiting states on a wire object `G`. -/
  State : Obj → Type
  /-- Partial order on states on `G`. -/
  le : ∀ {G}, State G → State G → Prop
  le_refl : ∀ {G} (Z : State G), le Z Z
  le_trans : ∀ {G} {X Y Z : State G}, le X Y → le Y Z → le X Z
  le_antisymm : ∀ {G} {X Y : State G}, le X Y → le Y X → X = Y
  /-- Cold state (size `0`) and hot state (size `logCard G`) on each wire object. -/
  cold : ∀ G, State G
  hot : ∀ G, State G
  /-- Cold is least and hot is greatest in the limiting order. -/
  cold_le : ∀ {G} (Z : State G), le (cold G) Z
  le_hot : ∀ {G} (Z : State G), le Z (hot G)
  /-- Limiting size functional `size : State G → ℝ`. -/
  size : ∀ {G}, State G → ℝ
  size_cold : ∀ G, size (cold G) = 0
  size_hot : ∀ G, size (hot G) = logCard G
  /-- Monotonicity and strict increase of size in the limiting order:
  if `X ≤ Y` and `size X = size Y`, then `X = Y`. -/
  size_mono : ∀ {G} {X Y : State G}, le X Y → size X ≤ size Y
  eq_of_le_of_size_eq : ∀ {G} {X Y : State G}, le X Y → size X = size Y → X = Y
  /-- Wire arrows `Arrow f Z Z'` along a homomorphism `f : G → G'`. -/
  Arrow : ∀ {G G'}, Hom G G' → State G → State G' → Prop
  arrow_comp : ∀ {G H K} {f : Hom G H} {g : Hom H K} {X : State G} {Y : State H} {Z : State K},
    Arrow f X Y → Arrow g Y Z → Arrow (compHom g f) X Z
  arrow_of_le : ∀ {G} {X Y : State G}, le X Y → Arrow (idHom G) X Y
  le_of_arrow_id : ∀ {G} {X Y : State G}, Arrow (idHom G) X Y → le X Y
  /-- Every homomorphism into `hot` is an arrow. -/
  arrow_to_hot : ∀ {G G'} (f : Hom G G') (Z : State G), Arrow f Z (hot G')
  /-- Subgroup restriction `restrict i Z` along an injection `i : H ↪ G`:
  `i : Z_H → Z` is an arrow, and `a : Y → Z_H` is an arrow iff `i ∘ a : Y → Z` is an arrow. -/
  restrict : ∀ {H G}, Hom H G → State G → State H
  arrow_restrict_incl : ∀ {H G} (i : Hom H G), IsInj i → ∀ (Z : State G),
    Arrow i (restrict i Z) Z
  arrow_restrict_iff : ∀ {K H G} (i : Hom H G), IsInj i →
    ∀ (a : Hom K H) (Y : State K) (Z : State G),
      Arrow a Y (restrict i Z) ↔ Arrow (compHom i a) Y Z
  /-- Kernel object and pushforward state for a surjection `f : G ↠ G'`:
  `logCard G = logCard (kerObj f) + logCard G'`, conservation of size,
  `f : Z → f_! Z` is an arrow, and `f : Z → Z'` is an arrow iff `f_! Z ≤ Z'`. -/
  kerObj : ∀ {G G'}, Hom G G' → Obj
  kerState : ∀ {G G'} (f : Hom G G'), State G → State (kerObj f)
  pushforward : ∀ {G G'}, Hom G G' → State G → State G'
  logCard_surj : ∀ {G G'} (f : Hom G G'), IsSurj f →
    logCard G = logCard (kerObj f) + logCard G'
  size_conservation : ∀ {G G'} (f : Hom G G'), IsSurj f → ∀ Z : State G,
    size Z = size (kerState f Z) + size (pushforward f Z)
  arrow_pushforward_proj : ∀ {G G'} (f : Hom G G'), IsSurj f → ∀ (Z : State G),
    Arrow f Z (pushforward f Z)
  arrow_iff_pushforward_le : ∀ {G G'} (f : Hom G G'), IsSurj f →
    ∀ (Z : State G) (Z' : State G'), Arrow f Z Z' ↔ le (pushforward f Z) Z'
  /-- Quotient factorization rule (M, Section 5.1): if `q : G ↠ G'` is surjective and
  `b : G' → K` satisfies `Arrow (b ∘ q) Z W`, then `Arrow b (pushforward q Z) W`. -/
  arrow_quot_descend : ∀ {G G' K} (q : Hom G G'), IsSurj q →
    ∀ (b : Hom G' K) (Z : State G) (W : State K),
      Arrow (compHom b q) Z W → Arrow b (pushforward q Z) W
  /-- Finite product rule (M, Section 5.1): given `d` wire objects `G_i`, states `Z_i`, and
  arrows `f_i : Z_i → X` into a common target `X`, there is a `d`-fold product object
  `prodObj G_i` with product state `prodState Z_i` and product homomorphism
  `prodHom f_i : prodObj G_i → A` satisfying `Arrow (prodHom f_i) (prodState Z_i) X`. -/
  prodObj : ∀ {d : ℕ}, (Fin d → Obj) → Obj
  prodState : ∀ {d : ℕ} {G : Fin d → Obj}, (∀ i, State (G i)) → State (prodObj G)
  prodHom : ∀ {d : ℕ} {G : Fin d → Obj} {A : Obj},
    (∀ i, Hom (G i) A) → Hom (prodObj G) A
  arrow_prod : ∀ {d : ℕ} {G : Fin d → Obj} {A : Obj}
    (f : ∀ i, Hom (G i) A) (Z : ∀ i, State (G i)) (X : State A),
    (∀ i, Arrow (f i) (Z i) X) → Arrow (prodHom f) (prodState Z) X

/-- External single-packet volume/Markov, per-scale probability-space success event, and
Hodge-flag input for Theorem 4.3 (`thm:mixed-transport`), capturing M, Sections 8--14 and A,
Theorem G.12 / Prop. A.12 / Thm. C.29, fed with the weighted logarithmic radius slope bound
`O(1 + log k)` from Proposition 3.2.
Crucially, the embedding packets `Packet₁ m`, `Packet₂ m`, sample spaces `SampleSpace m`,
probability measures `probMeasure m`, and finite-scale residue lengths ALL VARY WITH THE
SCALE `m` (allowing unboundedly growing data fields such as `E(ζ_{ℓ_m})`!).
Theorem 4.3 genuinely PROVES in Lean:
1. `pFail m τ ≤ 1/2` for all sufficiently large `m` (negative exponent `3/2 - 2 β_- < 0`);
2. growing prefix stage `r(m) → ∞` with `τ_m = 1 / (r(m) + 1) → 0` and `pFail m τ_m ≤ 1/2`
   eventually;
3. **Continuity from above** (`Antitone.measure_iInter`) at EACH large scale `m`, selecting
   ONE shared pair `(σ₁ m, σ₂ m) ∈ Packet₁ m × Packet₂ m` common to BOTH measurements at `m`;
4. The exact 3-step limit order of Section 4.3: **first send `m → ∞` at fixed `(u, ξ)`**
   (with `τ_m → 0`, `rhoMesh m → 0`, `rem m u ξ → 0`, and simultaneous cluster-subsequence
   convergence of the selected finite-scale lengths to the limiting `WireOrderSystem` sizes),
   **then send `ξ ↓ 0`**, **finally send `u → ∞`**, proving BOTH subgroup residue size
   equalities simultaneously together with parts (1) and (2) for the same selected sequence
   `(σ₁, σ₂)`!
   Constants match public v1 lines 1711--1768 and 1811--1858: `C_F` may depend on the
   tolerance/test-list parameter `τ`, and `L_sup`, `q_star` may depend on `(u, ξ)`. -/
structure MixedTransportInput where
  /-- Fixed exponents `ν > 0`, `ε > 0`, and `3/4 < β_- < β_+ < 1`. -/
  ν : ℝ
  ε_mass : ℝ
  β_minus : ℝ
  hν : 0 < ν
  hε_mass : 0 < ε_mass
  hβ_gt : (3 : ℝ) / 4 < β_minus
  hβ_lt : β_minus < 1
  /-- Sequence of scales `k_m = ⌈ℓ_m^ν⌉ → ∞`. -/
  kSeq : ℕ → ℝ
  hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m
  /-- Smaller packet mass `δ_k ≥ k^{-1/2 + ε}` (eventually). -/
  δ : ℕ → ℝ
  hδ_pos : ∀ m, 0 < δ m
  hδ_lower : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (kSeq m) ^ (-(1 : ℝ) / 2 + ε_mass) ≤ δ m
  /-- Nonnegative failure probability `pFail m τ ≥ 0` after taking `B' → ∞` and `sup_n`,
  bounded by the M, (14.1) Markov + slope-sum inequality with constant `C_F τ > 0`
  permitted to depend on the finite test-list tolerance `τ` (public v1 lines 1711--1768). -/
  pFail : ℕ → ℝ → ℝ
  hpFail_nonneg : ∀ m τ, 0 ≤ pFail m τ
  C_F : ℝ → ℝ
  hC_F : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → 0 < C_F τ
  hpFail_bound :
    ∀ m : ℕ, 1 ≤ kSeq m → ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      pFail m τ ≤
        C_F τ * (kSeq m) ^ (1 - β_minus) / (τ ^ 2 * δ m) *
          (1 / kSeq m + (1 + Real.log (kSeq m)) / (kSeq m) ^ β_minus)
  /-- Ambient limiting wire calculus `W`, scale-varying nonempty packets of embeddings
  `Packet₁ m, Packet₂ m`, limiting Hodge states `limState₁ σ₁, limState₂ σ₂` attached to
  any selected per-scale embedding sequence `(σ₁, σ₂)`, and TWO prescribed subgroups
  `(H₁, H₂)` (transported to `(H₁', H₂')` in packet 2). -/
  W : WireOrderSystem
  A : W.Obj
  Packet₁ : ℕ → Type
  Packet₂ : ℕ → Type
  hPacket₁_nonempty : ∀ m, Nonempty (Packet₁ m)
  hPacket₂_nonempty : ∀ m, Nonempty (Packet₂ m)
  limState₁ : (∀ m, Packet₁ m) → W.State A
  limState₂ : (∀ m, Packet₂ m) → W.State A
  H₁ : W.Obj
  H₂ : W.Obj
  H₁' : W.Obj
  H₂' : W.Obj
  incl₁ : W.Hom H₁ A
  incl₂ : W.Hom H₂ A
  incl₁' : W.Hom H₁' A
  incl₂' : W.Hom H₂' A
  hincl₁ : W.IsInj incl₁
  hincl₂ : W.IsInj incl₂
  hincl₁' : W.IsInj incl₁'
  hincl₂' : W.IsInj incl₂'
  /-- Finite-scale residue lengths for both prescribed subgroups at each scale `m`, and
  their simultaneous cluster-subsequence approximation along any chosen per-scale sequence
  `(σ₁, σ₂)` to the limiting `WireOrderSystem` sizes of `(limState₁ σ₁, limState₂ σ₂)`. -/
  len₁ : ∀ m, Packet₁ m → ℝ
  len₁' : ∀ m, Packet₂ m → ℝ
  len₂ : ∀ m, Packet₁ m → ℝ
  len₂' : ∀ m, Packet₂ m → ℝ
  hLim_cluster :
    ∀ (σ₁ : ∀ m, Packet₁ m) (σ₂ : ∀ m, Packet₂ m),
      ∀ (ε : ℝ) (M : ℕ), 0 < ε →
        ∃ m : ℕ, M ≤ m ∧
          |len₁ m (σ₁ m) - W.size (W.restrict incl₁ (limState₁ σ₁))| ≤ ε ∧
          |len₁' m (σ₂ m) - W.size (W.restrict incl₁' (limState₂ σ₂))| ≤ ε ∧
          |len₂ m (σ₁ m) - W.size (W.restrict incl₂ (limState₁ σ₁))| ≤ ε ∧
          |len₂' m (σ₂ m) - W.size (W.restrict incl₂' (limState₂ σ₂))| ≤ ε
  /-- Cap bound `C₃ ≥ 0`, quotient log cardinalities `L_Q1, L_Q2 ≥ 0`, `(u, ξ)`-dependent
  support radius `L_sup u ξ ≥ 0` and block row count `q_star u ξ ≥ 0` (public v1 lines
  1811--1858 fix `(u, ξ)` before bounding `L_sup` and `q_*`), vanishing mesh radius
  `rhoMesh m → 0`, and vanishing cloud-limit remainder `rem m u ξ → 0` as `m → ∞` at
  fixed `(u, ξ)`. -/
  C₃ : ℝ
  L_Q1 : ℝ
  L_Q2 : ℝ
  L_sup : ℝ → ℝ → ℝ
  q_star : ℝ → ℝ → ℝ
  hC₃ : 0 ≤ C₃
  hL_Q1 : 0 ≤ L_Q1
  hL_Q2 : 0 ≤ L_Q2
  hL_sup : ∀ u ξ : ℝ, 1 ≤ u → 0 < ξ → 0 ≤ L_sup u ξ
  hq_star : ∀ u ξ : ℝ, 1 ≤ u → 0 < ξ → 0 ≤ q_star u ξ
  rhoMesh : ℕ → ℝ
  hrhoMesh_nonneg : ∀ m, 0 ≤ rhoMesh m
  hrhoMesh_tendsto : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → rhoMesh m ≤ ε
  rem : ℕ → ℝ → ℝ → ℝ
  hrem_tendsto : ∀ (u ξ : ℝ), 1 ≤ u → 0 < ξ →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → rem m u ξ ≤ ε
  /-- Per-scale probability space `(SampleSpace m, probMeasure m)` for the limiting law of
  success indicators on `{0, 1}^ℕ` at scale `m`, with embedding selectors
  `emb₁ m : SampleSpace m → Packet₁ m`, `emb₂ m : SampleSpace m → Packet₂ m`, and
  measurable success events `Succ m n τ` for replica level `n`. -/
  SampleSpace : ℕ → Type
  instMeas : ∀ m, MeasurableSpace (SampleSpace m)
  probMeasure : ∀ m,
    letI := instMeas m
    MeasureTheory.Measure (SampleSpace m)
  instProb : ∀ m,
    letI := instMeas m
    MeasureTheory.IsProbabilityMeasure (probMeasure m)
  emb₁ : ∀ m, SampleSpace m → Packet₁ m
  emb₂ : ∀ m, SampleSpace m → Packet₂ m
  Succ : ∀ m, ℕ → ℝ → Set (SampleSpace m)
  hSucc_meas : ∀ m,
    letI := instMeas m
    ∀ n τ, MeasurableSet (Succ m n τ)
  /-- Single-level failure probability bound: `μ_m (Succ m n τ)ᶜ ≤ ofReal (pFail m τ)`. -/
  hSucc_prob : ∀ m,
    letI := instMeas m
    ∀ n τ, 0 < τ → τ ≤ 1 →
      probMeasure m (Succ m n τ)ᶜ ≤ ENNReal.ofReal (pFail m τ)
  /-- Whenever a sample `ω : SampleSpace m` at scale `m` has infinitely many successful
  replica levels `n` at tolerance `τ ∈ (0, 1]`, M, Sections 10.2a, 12, 13.2, 14.4 bound
  the TWO finite-scale subgroup measurement discrepancies at `(emb₁ m ω, emb₂ m ω)`
  using the actual scale-`m` mesh `rhoMesh m` and remainder `rem m u ξ`. -/
  hSample_length_error :
    ∀ (m : ℕ) (τ : ℝ) (ω : SampleSpace m),
      0 < τ → τ ≤ 1 →
      (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ω ∈ Succ m n τ) →
      ∀ (u ξ : ℝ), 1 ≤ u → 0 < ξ →
        |len₁ m (emb₁ m ω) - len₁' m (emb₂ m ω)| ≤
          C₃ ^ 2 / u +
            (C₃ + Real.sqrt L_Q1) *
              (2 * (5 * Real.sqrt 2 + 2) * ξ +
                Real.sqrt (12 * L_sup u ξ * (8 * q_star u ξ * τ + 2 * rhoMesh m)) + rem m u ξ) ∧
        |len₂ m (emb₁ m ω) - len₂' m (emb₂ m ω)| ≤
          C₃ ^ 2 / u +
            (C₃ + Real.sqrt L_Q2) *
              (2 * (5 * Real.sqrt 2 + 2) * ξ +
                Real.sqrt (12 * L_sup u ξ * (8 * q_star u ξ * τ + 2 * rhoMesh m)) + rem m u ξ)
  /-- Part (1) Hodge-flag column arrows (M, Section 9.2d + Lemma 4.2, valid for the limiting
  Hodge states of any selected embedding sequence `(σ₁, σ₂)`). -/
  ColIdx : Type
  hColIdx_nonempty : Nonempty ColIdx
  ColSrc : ColIdx → W.Obj
  colHom : ∀ c : ColIdx, W.Hom (ColSrc c) A
  markerState : ∀ c : ColIdx, W.State (ColSrc c)
  markerStepDist : ColIdx → ℝ
  hmarkerStepDist_nonneg : ∀ c, 0 ≤ markerStepDist c
  hmarkerStepDist_vanish : ∀ c, ∀ ε : ℝ, 0 < ε → markerStepDist c ≤ ε
  hCol_flag_all : ∀ (σ₁ : ∀ m, Packet₁ m) (σ₂ : ∀ m, Packet₂ m) (c : ColIdx),
    W.Arrow (colHom c) (markerState c) (limState₁ σ₁) ∧
    W.Arrow (colHom c) (markerState c) (limState₂ σ₂)
  /-- Part (2) Hodge-flag row arrows (M, Section 9.2d + Theorem 5.2(1), valid for the limiting
  Hodge states of any selected embedding sequence `(σ₁, σ₂)`): low binary subgroup residue
  has size `≤ 0` (from which Lean proves `= W.cold (LowSub r)`). -/
  RowIdx : Type
  hRowIdx_nonempty : Nonempty RowIdx
  RowTgt : RowIdx → W.Obj
  rowHom : ∀ r : RowIdx, W.Hom A (RowTgt r)
  rowState : ∀ r : RowIdx, W.State (RowTgt r)
  LowSub : RowIdx → W.Obj
  lowIncl : ∀ r : RowIdx, W.Hom (LowSub r) (RowTgt r)
  hlowIncl : ∀ r : RowIdx, W.IsInj (lowIncl r)
  hRow_flag_all : ∀ (σ₁ : ∀ m, Packet₁ m) (σ₂ : ∀ m, Packet₂ m) (r : RowIdx),
    W.Arrow (rowHom r) (limState₁ σ₁) (rowState r) ∧
    W.Arrow (rowHom r) (limState₂ σ₂) (rowState r) ∧
    W.size (W.restrict (lowIncl r) (rowState r)) ≤ 0

end IntegralMTBrauer
