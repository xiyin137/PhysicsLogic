# Seiberg Duality 1994

## Source

- Nathan Seiberg,
  *Electric-Magnetic Duality in Supersymmetric Non-Abelian Gauge Theories*.
- arXiv:hep-th/9411149v1, submitted November 20, 1994.
- Original TeX: `https://arxiv.org/e-print/hep-th/9411149v1`.
- Stable v1 PDF: `https://arxiv.org/pdf/hep-th/9411149v1`.

## Local Archive

- `references/seiberg-duality-1994/seiberg-duality-1994-v1.tar.gz`:
  original v1 source bundle, SHA-256
  `8c42f49f4910028e65aa4c1b0e7b7f5ddfb6fa776d1577904f0891f30f1c7004`.
- `references/seiberg-duality-1994/source-v1/seiberg-duality-1994-v1.tex`:
  unpacked author TeX.
- `references/seiberg-duality-1994/seiberg-duality-1994-v1.pdf`:
  22-page v1 PDF, SHA-256
  `2748acc0d623fbb82643159a381b017e0d7c8670750327ca62ead39088ba4d3e`.

## Why This Benchmark

This paper tests a logical form not supplied by the earlier benchmarks:
a duality proposal supported by several independent, exact consistency
checks. The evidence must not be silently promoted to a proof of duality.

The first target covers the `SU(N_c)` theory:

- electric `SU(N_c)` SQCD with `N_f` flavors;
- proposed magnetic `SU(N_f-N_c)` theory with `N_f` dual flavors and an
  elementary meson;
- meson and baryon charge matching;
- the charge check for `W=M q q-tilde`;
- all six continuous 't Hooft anomaly coefficients in equation (3.5);
- the meson unitarity bound at the lower edge of the conformal window;
- involutivity of the gauge-rank map;
- the one-flavor mass deformation and magnetic Higgsing test.

## Scope

### Dual Dictionary

1. retain Seiberg's claim that the electric and magnetic descriptions have
   the same infrared physics as an explicit author proposal;
2. define the magnetic color number as `N_f-N_c`;
3. encode the electric and magnetic quark representations under their gauge
   group and both `SU(N_f)` flavor factors, in addition to baryon and `R`
   charges;
4. encode the electric meson as the two-field composite `Q Q-tilde` and the
   magnetic meson as one independent elementary meson field;
5. prove that the electric composite meson and elementary magnetic meson
   have the same non-Abelian flavor representations;
6. encode the electric and magnetic baryons as the integer field products
   `Q^N_c` and `q^(N_f-N_c)`;
7. prove that the meson pair and baryon pair have equal baryon and `R`
   charges;
8. encode the magnetic superpotential monomial as exactly
   `M q q-tilde`;
9. prove that its magnetic gauge index and both flavor indices contract
   fundamental-antifundamental pairs to singlets;
10. prove that this monomial has baryon charge zero and `R` charge two;
11. record that magnetic `q` and `q-tilde` transform as a fundamental and
   antifundamental pair under `SU(N_f-N_c)`.

### Anomaly Matching

1. calculate the six electric anomaly coefficients from the electric
   gaugino and quark fermions;
2. calculate the magnetic coefficients from the magnetic gaugino, dual
   quarks, and meson fermions;
3. reduce both calculations to the values displayed in equation (3.5);
4. prove in Lean that all six coefficients agree.

### Conformal-Window Check

1. retain the existence of the interacting fixed point throughout
   `3N_c/2 < N_f < 3N_c` as Seiberg's explicit claim, not a proved result;
2. import the superconformal relation
   `D(M)=3(N_f-N_c)/N_f`;
3. import the scalar unitarity bound `D(M)>=1`;
4. prove that this is equivalent to `3N_c<=2N_f`, locating the lower edge.

### Dual of the Dual

1. apply the color map twice;
2. prove `N_f-(N_f-N_c)=N_c` when `N_c<=N_f`;
3. represent the second-dual superpotential exactly as
   `W=(M-Q Q-tilde)N`;
4. retain the two meson F-term equations
   `M-Q Q-tilde=0` and `N=0` as the exact output of the paper's
   differentiation step;
5. prove in Lean that these equations identify `M=Q Q-tilde` and remove
   `N`, restoring the original meson content.

### One-Flavor Mass Deformation

1. add one nonzero electric flavor mass;
2. represent the full mass-deformed magnetic superpotential as the finite
   flavor sum `M^i_j q_i q-tilde^j + m M^last_last`;
3. retain all three meson F-term equations in (4.13):
   `q_last q-tilde_last=-m`,
   `q_i q-tilde_last=0`, and `q_last q-tilde^j=0` for light indices;
4. prove that both last-flavor fields have nonzero expectation values while
   retaining the two light-last orthogonality families;
5. inherit the fundamental-antifundamental magnetic representation assignment
   from the certified dual dictionary;
6. apply the fundamental-condensate Higgsing principle to that pair;
7. retain all three massive-quark F-term equations in (4.14), setting
   `M^last_last`, `M^i_last`, and `M^last_j` to zero;
8. prove the rank identity
   `(N_f-N_c)-1=(N_f-1)-N_c`;
9. retain the calculation leaving `N_f-1` light flavors and represent
   equation (4.15) as the original cubic finite sum restricted to those
   light indices;
10. conclude that the deformed magnetic theory has exactly the rank and
   field form predicted as the dual of the deformed electric theory.

## Logical Cautions

- The duality itself is an author proposal. Anomaly matching, operator
  matching, involutivity, and deformation consistency are evidence and
  consistency conditions, not a microscopic proof.
- The existence of the interacting fixed point over the full conformal
  window is explicitly stated by Seiberg as an unproved assumption.
- Matching global charges does not by itself identify two operators. It is
  a necessary part of the proposed operator dictionary. The formalization
  therefore records composite versus elementary field content and quark
  powers separately from the charge equalities.
- Non-Abelian representation labels are explicit paper-local data. The
  formalization checks the meson representation match and all three
  contractions in `M q q-tilde`; it does not infer invariance from the
  monomial's name.
- The dual-of-dual field reduction is not represented by an opaque
  "returns to the original theory" predicate. Equation (3.6), its two
  F-term outputs, and the checked elimination `M=Q Q-tilde`, `N=0` are
  separate semantic steps.
- The six anomaly calculations suppress the common quadratic and cubic
  flavor indices exactly as equation (3.5) does.
- The F-term deduction to a nonzero condensate is checked in Lean. The
  physical statement that a fundamental-antifundamental condensate Higgses
  one color is an explicit theorem hypothesis; the representation assignment
  itself is a distinct source-mapped premise.
- The mass-deformation semantics use indexed quark, antiquark, and meson
  components. Equations (4.13) and (4.14) are represented componentwise,
  including their light-flavor quantifiers, rather than by a single
  last-flavor product or a prose label.
- The low-energy integration of massive fields and the surviving
  superpotential are retained as the exact output of the paper's calculation.
  Equation (4.15) is an equality to the finite cubic sum restricted to the
  surviving light indices. The realized Higgsed rank and light-flavor count
  are stored as numerical data and proved equal to `N_f-N_c-1` and `N_f-1`.
- The special endpoint `N_f=N_c+2`, where broken-group instantons modify the
  low-energy superpotential, is outside this first mass-deformation route.

## Non-Goals

- proving the existence of either interacting fixed point;
- constructing the duality from a microscopic path integral;
- rebuilding representation theory of all non-Abelian flavor groups beyond
  the paper's fundamental, antifundamental, singlet, and contraction data;
- proving anomaly formulas from an index theorem;
- deriving the NSVZ beta function;
- proving superconformal representation theory;
- deriving magnetic Higgsing from a scalar potential;
- evaluating the endpoint instanton correction;
- covering the `SO(N_c)` series in section 5.

## Acceptance Criteria

- every consistency route terminates in a substantive checked theorem;
- the proposal and the fixed-point claim retain their conjectural status;
- all six anomaly equalities are checked algebraically;
- the field representation table and all non-Abelian contractions in
  `M q q-tilde` are represented and checked;
- the dual-of-dual route contains equation (3.6), explicit meson F-terms,
  and a checked elimination theorem;
- the mass-deformation route uses the F-term, condensate, Higgsing, rank
  identity, magnetic matter representations, all component equations
  (4.13)-(4.14), and the light finite-sum superpotential (4.15) as distinct
  steps;
- all routes depending on the dual dictionary consume a certified dictionary
  route rather than duplicating its outputs as independent hypotheses;
- source maps and coverage are exhaustive and premise-sensitive;
- no `sorry`, `admit`, custom `axiom`, or proof-carrying claim wrapper occurs.
