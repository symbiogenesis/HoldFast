/* SPDX-License-Identifier: Apache-2.0 */

static int sent;

int deliver(_Bool allowed)
{
    if (allowed) {
        ++sent;
    }
    return sent;
}
