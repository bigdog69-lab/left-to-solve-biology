# Sparse preconditioner extension

The original local computation forms a point preconditioner R by forward elimination. Its derivation is unnecessary for the proof. The only thing required of R is that it achieves the explicit residual and derivative bounds.

For a sparse column coefficient we encode its row number in the low nine bits, its sign in bit 9, its absolute value in the next 150 bits, and its radius in the remaining high bits. Each row of R has 383 integer coefficients at scale 2⁻¹²⁸. Each coefficient occupies 149 bits, including a sign bit. The unscaled integers are split into positive and negative parts. The dot-product reduction uses two unsigned accumulators for the signed center and one for the radius. Its soundness theorem interprets the sum of the basis contributions exactly. The 3,045 entries include the linking equations and the tangent normalization.

The residual has scale 2⁻¹⁹² and is multiplied by a row at scale 2⁻¹²⁸. The resulting enclosure is compared against the row’s residual allowance multiplied by 2¹²⁸ in the integer check. The derivative columns have scale 2⁻¹²⁸. The diagonal correction uses 2²⁵⁶ and each entry’s error allowance has scale 2⁻⁶⁴, leading to the multiplication by 2¹⁹².

There are 383 × (3,045 + 383) = 1,312,924 sparse term visits. `HHSparse.lean` proves the soundness of the signed center and unsigned radius arithmetic over the reals. `HHRawFold.lean` converts the checked arithmetic into the precise hypotheses of the fold theorem. It remains necessary to establish the actual flow and jet enclosures, their relation to the sparse columns, and the physical return segments.
