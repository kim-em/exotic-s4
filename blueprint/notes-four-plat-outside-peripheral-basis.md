# Physical meridians in the exterior free basis

Paper X, §3.1, Figure 4 and lines 947–955 place the crossing circle around
strands 1 and 2. Section 3.2, lines 1034–1039 use the top strand meridians
in the four-plat presentation.

At height zero, `exists_outsideMarkStrandMeridian_basis_radius` identifies the
positive physical meridian of each of the two right strands with its peripheral
generator `FreeGroup.of i.succ` in `outsideMarkGeometricGroup`. For every
meridian ball `B` below the threshold from the physical winding theorem, the
circle has radius `B.radius / 2` and starts at parameter `1`. A path in the
exterior overlap from `outsideMark` to that point exists with nonnegative
imaginary coordinate. The identification holds for every such path, using
its reverse to close the based loop.

The physical meridian has winding number `1` in the right-factor coordinate
and stays within distance `1/2` of its puncture in that coordinate. The
exterior winding comparison gives the peripheral class in the same basis in
which `outsideMarkGeometricGroup_apply_circle` sends the positive disk circuit
`outsideMarkCircuit` to `FreeGroup.of 0`.
