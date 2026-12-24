// SPDX-License-Identifier: Apache-2.0
use std::{env, path::PathBuf, process::Command};

// This local crate accepts only the reviewed output of [the packet lowerer](../../../toolchain/first_slice.py).
const EXPECTED_COMPONENT_SHA256: &str = "41b3cf1fc6ff9fc92a363b0bc3ac661604fee0df951601cdd82fa74a7e00dd70";

fn main() {
    assert_eq!(env::var("TARGET").unwrap(), "aarch64-unknown-linux-gnu");
    assert_eq!(env::var("HOST").unwrap(), env::var("TARGET").unwrap());
    println!("cargo::rerun-if-changed=abi.c");
    println!("cargo::rerun-if-changed=packet.c");
    let checksum_output = Command::new("/usr/bin/sha256sum").arg("packet.c").output().unwrap();
    assert!(checksum_output.status.success());
    assert_eq!(checksum_output.stdout, format!("{EXPECTED_COMPONENT_SHA256}  packet.c\n").as_bytes());

    let output_dir = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let packet_object = output_dir.join("packet.o");
    assert!(Command::new("/usr/bin/cc")
        .args(["-std=c11", "-ffreestanding", "-O2", "-Wall", "-Werror", "-Wno-unused-function",
               "-c", "abi.c", "-o"])
        .arg(&packet_object).status().unwrap().success());
    assert!(Command::new("/usr/bin/ar").arg("rcsD")
        .arg(output_dir.join("libholdfast_packet.a")).arg(&packet_object).status().unwrap().success());
    println!("cargo::rustc-link-search=native={}", output_dir.display());
    println!("cargo::rustc-link-lib=static=holdfast_packet");
}
