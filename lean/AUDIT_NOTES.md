# Scope and proof correspondence

Version 1.10 · December 12, 2026 · Dave Goel

The source is *Ntalampekos's (2026) topological Schottky problem has a negative answer*, v1.03, 30 pages. The frozen PDF MD5 is `6da70e14d7072ad82f2f00252562a9c4`. The TeX MD5 is `006bc68c8898691c91a1f03f37a9591e`. The comparison covers the equivalence in Theorem 1.1 (lines 307–317). The other parts of that theorem, the combinatorial calculation in Theorem 1.2 (lines 323–331 and 477–486), and Theorem 1.5(a) (lines 345–355 and 830–840) are library results.

## Parallel chains

An index `k` represents the paper's row `k+2`. Column `j` starts at zero. The homeomorphism acts on the entire one-point compactification of the complex plane. Round regions encompass open disks, exteriors of closed disks with infinity included, and halfplanes. The component bijection follows from equality of the complementary sets. All individual regions have embedded circle frontiers, meet only their immediate neighbors within the same row, and satisfy nullity in every continuous metric image of the compactified plane. The library applies the criterion to linear and quadratic row lengths.

For necessity the paper normalizes infinity with a Möbius transformation. The Lean proof chooses one of two disjoint compact coordinate neighborhoods that avoids the preimage of infinity. A fixed fraction of each sufficiently large row lies inside the chosen neighborhood. Compactness and injectivity give a uniform positive separation of the image endpoints. The disk area bound and finite Cauchy–Schwarz then give summability. For sufficiency the proof interpolates between the actual heights and the tail-sum heights, extends the resulting order isomorphism to a sphere homeomorphism, and maps the stated ellipses to round disks.

## Vertex modulus

For positive integer subdivision lengths, the tree statement counts the root once. A non-root vertex records a nonempty binary word and a phase along its last subdivided edge. The lower estimate integrates arbitrary admissible vertex weights against the fair Bernoulli branch measure. The upper estimate normalizes finite-level metrics of constant ray length. Matching bounds give an exact formula, including zero for a divergent series. The graph companion identifies these branches with all injective adjacent walks starting at the root and proves equality of their weighted lengths and moduli. The unmodified binary tree has modulus one half.

The cap statement assumes one homeomorphism onto the chordal unit sphere mapping all regions to pairwise disjoint open spherical caps. The two endpoint sets are compact and disjoint. The separation uses the Euclidean distance induced on the unit two-sphere in three dimensions. Squared chordal diameter times pi is at most four times the cap's spherical area. Summing over disjoint caps gives the upper bound with constant 16. Optimality of that constant is outside the claim. The admissibility proof counts repeated vertices once per chain. The complement-level companion proves caps are open and connected and recovers the matching between individual regions from the homeomorphism of complementary sets. The two sphere presentations serve their respective results independently.

The package does not claim the circle-packing characterization of arbitrary binary-tree realizations, the countable-accumulation theorem, or the remaining gasket and triangulation uniformization theorems. The proofs have no external mathematical hypotheses beyond the printed input data. OpenAI Codex authored the Lean files. A Claude Duet blueprint informed the initial decomposition.
