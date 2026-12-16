#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
lean --version
lean -DautoImplicit=false -DrelaxedAutoImplicit=false Extended.lean
