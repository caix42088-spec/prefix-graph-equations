param(
    [Parameter(Mandatory)]
    [string] $MathlibProject,

    [string] $LeanBin
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'

$project = (Resolve-Path -LiteralPath $MathlibProject).Path
$expected = (Get-Content -LiteralPath (Join-Path $PSScriptRoot 'lean-toolchain') -Raw).Trim()
$toolchain = (Get-Content -LiteralPath (Join-Path $project 'lean-toolchain') -Raw).Trim()
if ($toolchain -ne $expected) {
    throw "Expected $expected in the Mathlib project."
}

$sources = @('PathCriterion', 'LeastSolution', 'StrictChains', 'MainTheorem', 'P1Core', 'LeastRatio', 'ProfileConstruction', 'TraceRigidity', 'P1Main', 'StrictComparison', 'EnvelopeNormalization', 'ForwardEdgeBound', 'UpperReconstruction', 'DiscountAccumulation', 'Audit')
$build = Join-Path ([IO.Path]::GetTempPath()) ("prefix-graph-audit-" + [Guid]::NewGuid().ToString('N'))
[IO.Directory]::CreateDirectory($build) | Out-Null
$savedLeanPath = $env:LEAN_PATH
$savedProcessPath = $env:Path
$separator = [IO.Path]::PathSeparator

Push-Location -LiteralPath $project
try {
    if ($LeanBin) {
        $bin = (Resolve-Path -LiteralPath $LeanBin).Path
        $env:Path = "$bin$separator$savedProcessPath"
    }
    $env:LEAN_PATH = $build
    $lake = (Get-Command lake -CommandType Application).Source
    & $lake env lean --version
    if ($LASTEXITCODE -ne 0) { throw 'Lean version check failed.' }

    foreach ($name in $sources) {
        $inputFile = Join-Path $build "$name.lean"
        Copy-Item -LiteralPath (Join-Path $PSScriptRoot "$name.lean") -Destination $inputFile
        $sha = (Get-FileHash -LiteralPath $inputFile -Algorithm SHA256).Hash.ToLowerInvariant()
        Write-Output "SHA256 $name.lean $sha"
        & $lake env lean '-DwarningAsError=true' "--root=$build" -o (Join-Path $build "$name.olean") $inputFile
        if ($LASTEXITCODE -ne 0) { throw "$name.lean failed with exit code $LASTEXITCODE." }
    }
    Write-Output "Verified $($sources.Count) Lean modules from source."
}
finally {
    Pop-Location
    $env:LEAN_PATH = $savedLeanPath
    $env:Path = $savedProcessPath
    foreach ($name in $sources) {
        foreach ($extension in @('lean', 'olean', 'olean.private', 'olean.server')) {
            $temporaryFile = Join-Path $build "$name.$extension"
            if (Test-Path -LiteralPath $temporaryFile) {
                Remove-Item -LiteralPath $temporaryFile
            }
        }
    }
    if (-not (Get-ChildItem -LiteralPath $build -Force)) {
        [IO.Directory]::Delete($build)
    }
}
